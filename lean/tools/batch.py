"""Run the longest remaining classes first, after measuring N15 and H9 separately."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess as sp
import sys
import time

from certificates import NAMES
from class_run import LOGS, MAX_CPU, parse_record
from win_job import MIN_FREE, MAX_SINGLE, available, live_peaks

GiB = 1024**3
HERE = Path(__file__).resolve().parent


def read_status(file):
    # Windows readers can race a rename. Never infer completion from missing telemetry.
    for attempt in range(50):
        try:
            return json.loads(file.read_bytes())
        except (OSError, ValueError):
            if attempt == 49:
                raise
            time.sleep(.02)


def reference(root):
    prev = json.loads((root / "measure/class-regression.json").read_bytes())
    times = {r["class"]: r["cpu_s"] for r in prev["classes"]}
    if sorted(times) != sorted(NAMES) or min(times.values()) <= 0:
        raise ValueError("expected all 35 historical CPU measurements")
    return times


def estimate(times, rows):
    return sum(r["cpu_s"] for r in rows.values()) * sum(times.values()) / sum(times[k] for k in rows)


def measured(root, name):
    logs = root / LOGS
    row = read_status(logs / f"{name}.json")
    job = read_status(logs / f"{name}.log.json")
    if parse_record(root, name, logs / f"{name}.log", job) != row:
        raise ValueError("inconsistent build record for " + name)
    return row


def parallelism(rows, cap, initial=None):
    if not {"N15", "H9"} <= set(rows):
        raise ValueError("N15 and H9 measurements required")
    peak = max(r["peak_ws_bytes"] for r in rows.values())
    ram = available() if initial is None else initial
    cpu = os.cpu_count() or 1
    # Estimate one worker from the largest sample plus 512 MiB for Lake and its launcher.
    unit = peak + GiB // 2
    budget = ram // 2
    jobs = min(10, cap, cpu-4, budget // unit, (ram-MIN_FREE) // unit)
    if jobs < 1 or peak > MAX_SINGLE:
        raise MemoryError(f"insufficient headroom: {ram} bytes available, largest sample {peak}")
    return dict(jobs=jobs, cap=cap, available_bytes=ram, budget_bytes=budget,
                per_worker_bytes=unit, logical_cpus=cpu, reserve_bytes=MIN_FREE,
                individual_limit_bytes=MAX_SINGLE)


def check_memory(free, single, total, budget):
    if single > MAX_SINGLE:
        raise MemoryError(f"individual peak {single} above {MAX_SINGLE}")
    if free < MIN_FREE:
        raise MemoryError(f"available physical memory {free} below {MIN_FREE}")
    if total > budget:
        raise MemoryError(f"sum of peaks {total} above {budget}")


def run_batch(root, cap, *, running=None, initial=None, calibration=None):
    logs = root / LOGS
    times = reference(root)
    active = dict(running or {})
    rows = {k: measured(root, k) for k in NAMES if k not in active and (logs / f"{k}.json").exists()}
    # On a fresh replay the two published samples are sizing data only.
    # They never populate rows or remove any class from the queue.
    samples = calibration if calibration is not None else rows
    decision = parallelism(samples, cap, initial)
    forecast = estimate(times, rows or samples)
    if forecast > MAX_CPU:
        raise RuntimeError(f"estimated CPU time {forecast / 3600:.3f} h exceeds 50 h")
    decision["forecast_cpu_s"] = round(forecast, 3)
    print(json.dumps(decision), flush=True)
    save_as = "handoff.json" if active else "concurrency.json"
    (logs / save_as).write_text(json.dumps(decision, indent=2) + "\n", encoding="utf8")
    pending = sorted(set(NAMES) - set(rows) - set(active), key=times.__getitem__)
    budget = decision["budget_bytes"]
    unit = decision["per_worker_bytes"]
    stats = dict(max_active=len(active), min_free_bytes=available(), max_sum_bytes=0, max_class_sum_bytes=0,
                 dispatch_order=sorted(active, key=times.__getitem__, reverse=True))
    try:
        while pending or active:
            if (logs / "hold.json").is_file():
                raise RuntimeError("dispatch on hold")
            current, single, total, class_sum, reserved = 0., 0, 0, 0, 0
            for name, proc in list(active.items()):
                if proc.poll() is None:
                    f = logs / f"{name}.log.json"
                    if not f.is_file():
                        reserved += unit
                        continue
                    state = read_status(f)
                    if state["stop_reason"]:
                        raise RuntimeError(f"{name}: {state['stop_reason']}")
                    current += state["cpu_s"]
                    peaks = live_peaks(state["active_pids"])
                    largest = max([state["peak_ws_bytes"], *peaks])
                    single = max(single, largest)
                    class_sum += largest
                    group = max(largest, sum(peaks))
                    total += group
                    reserved += max(unit, group)
                    continue
                if proc.returncode:
                    raise RuntimeError(f"{name}: see {name}.log")
                del active[name]
                rows[name] = measured(root, name)
                single = max(single, rows[name]["peak_ws_bytes"])
                forecast = estimate(times, rows)
                print(f'{len(rows)}/35 {name}, projected total CPU {forecast/3600:.3f} h', flush=True)
                if forecast > MAX_CPU:
                    raise RuntimeError("projected CPU exceeds 50 h")
            if current + sum(r["cpu_s"] for r in rows.values()) > MAX_CPU:
                raise RuntimeError("CPU exceeds 50 h")
            free = available()
            stats["min_free_bytes"] = min(stats["min_free_bytes"], free)
            stats["max_sum_bytes"] = max(stats["max_sum_bytes"], total)
            stats["max_class_sum_bytes"] = max(stats["max_class_sum_bytes"], class_sum)
            check_memory(free, single, total, budget)
            if pending and len(active) < decision["jobs"] and reserved+unit <= budget and free >= MIN_FREE+unit:
                name = pending.pop()
                active[name] = sp.Popen([sys.executable, "-u", str(HERE / "class_run.py"), name],
                                        cwd=root, creationflags=sp.CREATE_NO_WINDOW)
                stats["dispatch_order"].append(name)
                stats["max_active"] = max(stats["max_active"], len(active))
            if not active and pending:
                raise MemoryError("insufficient headroom for next job")
            if active:
                time.sleep(.25)
    except BaseException as error:
        # Stop dispatch, report immediately and allow all issued builds to finish normally.
        message = dict(reason=str(error), active=list(active), **stats)
        print(json.dumps(message), flush=True)
        (logs / "dispatch-stop.json").write_text(json.dumps(message, indent=2) + "\n", encoding="utf8")
        for proc in active.values():
            proc.wait()
        raise
    summary = dict(classes=[rows[n] for n in NAMES],
                   cpu_s=round(sum(r["cpu_s"] for r in rows.values()), 6),
                   peak_ws_bytes=max(r["peak_ws_bytes"] for r in rows.values()))
    (logs / "resources.json").write_text(json.dumps(stats, indent=2) + "\n", encoding="utf8")
    (logs / "classes.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf8")
    print(f'35/35, CPU {summary["cpu_s"]/3600:.3f} h', flush=True)
    return summary
