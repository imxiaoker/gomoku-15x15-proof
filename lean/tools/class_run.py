"""One fresh Windows Lake job per literal class. Use a clean tree and verified inputs."""
import argparse
import json
import os
from pathlib import Path
import re
from win_job import run

BUILD = Path(".lake/build")
LOGS = Path("measure/runs")
MAX_CPU = 50 * 3600
MAX_WS = 8 * 1024 ** 3


def parse_record(root, name, log, job):
    # A cached elaboration would merely print the previous timings again.
    text = log.read_text(encoding="utf-8").replace("\\", "/")
    module = "Classes." + name
    if job["returncode"] or job.get("stop_reason") or job["peak_ws_bytes"] > MAX_WS:
        raise RuntimeError(f"{module} failed: {job}\n{text[-2400:]}")
    if f"Built {module} (" not in text or f"Replayed {module} " in text:
        raise ValueError(f"{module}: expected fresh elaboration")
    times = re.findall(rf"Classes/{name}\.lean:\d+:\d+: time: (\d+)ms", text)
    if len(times) != 2:
        raise ValueError(f"{module}: missing command times in {log}")
    setup = json.loads((root / BUILD / f"ir/Classes/{name}.setup.json").read_bytes())
    plugins = [Path(p["path"]).name for p in setup["plugins"]]
    for lib in ("Gomoku", "Bench"):
        if not any(p.endswith(f"_{lib}.dll") for p in plugins):
            raise ValueError(f"{lib} precompilation missing: {plugins}")
    libdir = root / BUILD / "lib/lean"
    dll, = libdir.glob(f"*_Classes_{name}.dll")
    olean = libdir / f"Classes/{name}.olean"
    sizes = dict(olean_bytes=olean.stat().st_size, dll_bytes=dll.stat().st_size)
    if min(sizes.values()) <= 0 or min(job[k] for k in ("wall_s", "cpu_s", "peak_ws_bytes")) <= 0:
        raise ValueError(f"{module}: invalid measurements")
    stages = {}
    for suffix, field in (("", "lean"), (":c.o", "object"), (":dynlib", "link")):
        match = re.search(rf"Built {re.escape(module + suffix)} \(([^)]+)\)", text)
        if not match:
            raise ValueError(f"{module}{suffix} missing in {log}")
        stages[field] = match[1]
    return {"class": name, "cell": [15 - int(name[1:]), ord(name[0])-65],
            "wall_s": job["wall_s"], "cpu_s": job["cpu_s"], "peak_ws_bytes": job["peak_ws_bytes"],
            "total_processes": job["total_processes"], "measured_processes": job["measured_processes"],
            "embed_ms": int(times[0]), "checked_ms": int(times[1]),
            "lake_times": stages, "plugins": plugins, **sizes}


def build(root, name, limit=MAX_CPU):
    if not re.fullmatch("[H-O](9|1[0-5])", name) or not (root / f"Classes/{name}.lean").is_file():
        raise ValueError(name)
    logs = root / LOGS
    logs.mkdir(parents=True, exist_ok=True)
    dest = logs / f"{name}.json"
    log = logs / f"{name}.log"
    if dest.exists() or log.exists() or (root / BUILD / f"lib/lean/Classes/{name}.olean").exists():
        raise FileExistsError(f"{name}: fresh build required")
    if not (root / f"data/{name}.gkpc").is_file():
        raise FileNotFoundError(f"missing input for {name}")
    print(f"Starting {name}", flush=True)
    cmd = ["lake", "--no-cache", "-Kprecompile=true", "build", f"+Classes.{name}:dynlib"]
    job = run(cmd, root, log, cpu_limit_s=limit)
    row = parse_record(root, name, log, job)
    dest.write_text(json.dumps(row, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(row), flush=True)
    return row


def confirm_finished(root, name):
    """When two queue controllers overlap at handoff, only acknowledge a finished batch."""
    logs = root / LOGS
    data = json.loads((logs / "classes.json").read_bytes())
    result, = [r for r in data["classes"] if r["class"] == name]
    job = json.loads((logs / f"{name}.log.json").read_bytes())
    if parse_record(root, name, logs / f"{name}.log", job) != result:
        raise RuntimeError(f"inconsistent handoff for {name}")
    print(f"Confirmed completed build {name}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("name")
    parser.add_argument("--limit", type=float, default=MAX_CPU)
    opt = parser.parse_args()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    if (LOGS / "classes.json").is_file():
        confirm_finished(Path.cwd(), opt.name)
    else:
        build(Path.cwd(), opt.name, opt.limit)
