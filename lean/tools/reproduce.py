"""Rebuild the upper bound on Windows offline from an unpacked data package."""
from __future__ import annotations

import argparse
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile
import time
import zipfile

sys.dont_write_bytecode = True  # Leave the unpacked source tree untouched.

from batch import available, estimate, measured, reference, run_batch
from build_inventory import inventory
from certificates import NAMES, prepare, save, verify_staged
from class_run import build, LOGS, MAX_CPU
from win_job import MIN_FREE, run

ROOT = Path(__file__).resolve().parents[1]
LAKE = ["lake", "--no-cache", "-Kprecompile=true"]
LEAN = ["lake", "--no-cache", "env", "lean"]
VERSION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


def export(dest, git_archive):
    if dest is None:
        dest = Path(tempfile.mkdtemp(prefix="lean-build-", dir=ROOT.parent))
    else:
        if ROOT in dest.parents:
            raise ValueError("Choose a new build directory outside the Lean source tree")
        dest.mkdir(parents=True, exist_ok=False)
    if git_archive:
        ref = sp.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        raw = sp.check_output(["git", "archive", "--format=zip", ref], cwd=ROOT)
        with zipfile.ZipFile(io.BytesIO(raw)) as archive:
            archive.extractall(dest)
    else:
        ref = "local copy"
        # Only source, documentation, fixtures and reference records belong in
        # an export. In particular never reuse data/, .lake/ or measure/runs/.
        excluded = {".git", ".lake", "data", "__pycache__", "build", "dist",
                    "runs", "generated", ".venv", ".pytest_cache"}
        extensions = {".lean", ".py", ".md", ".sha256", ".json", ".txt", ".gkpc"}
        metadata = {"lean-toolchain", ".gitignore", ".gitattributes"}

        def ignore(directory, names):
            return [n for n in names if n in excluded or
                    (n not in metadata and Path(n).suffix not in extensions
                     and not (Path(directory) / n).is_dir())]

        shutil.copytree(ROOT, dest, ignore=ignore, dirs_exist_ok=True)
    if any((dest / p).exists() for p in (".lake", ".git", "data", LOGS)):
        raise ValueError("Unexpected build state in export")
    save(dest / LOGS / "source.txt", (ref + "\n").encode())
    print(f"Exported {ref} to {dest}", flush=True)
    return dest


def use_toolchain():
    # Bypass the elan proxies. A missing installation must fail locally, even
    # if elan would otherwise fetch the toolchain named in lean-toolchain.
    home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")).resolve()
    folder = home / "toolchains" / "leanprover--lean4---v4.36.0" / "bin"
    for name in ("lean.exe", "lake.exe"):
        if not (folder / name).is_file():
            raise FileNotFoundError("Install Lean 4.36.0 with elan first and check ELAN_HOME")
    os.environ["PATH"] = os.pathsep.join([str(folder), str(Path(sys.executable).parent),
                                          os.environ.get("PATH", "")])
    os.environ.update(PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1", LEAN_NUM_THREADS="4")
    version = sp.check_output([str(folder / "lean.exe"), "--version"], text=True).strip()
    if "version 4.36.0, x86_64-w64-windows-gnu," not in version or VERSION not in version:
        raise RuntimeError(version)
    print(version, flush=True)
    if json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"] != []:
        raise ValueError("Expected a project without external packages")


def execute(label, command, show=False):
    log = ROOT / LOGS / (label + ".log")
    print(f"[{label}] " + " ".join([Path(command[0]).name, *command[1:]]), flush=True)
    job = run(command, ROOT, log)
    output = log.read_text(encoding="utf-8")
    if job["returncode"] != 0 or job["stop_reason"]:
        raise RuntimeError(f"{label}: {job}\n{output[-4000:]}")
    if show:
        print(output, end="" if output.endswith("\n") else "\n", flush=True)
    print(f'{label} {job["wall_s"]:.3f} s, CPU {job["cpu_s"]:.3f} s, '
          f'peak {job["peak_ws_bytes"]/2**20:.1f} MiB', flush=True)
    return output


def preflight(step):
    if available() < MIN_FREE:
        raise MemoryError("low system memory")
    execute("scan-" + step, [sys.executable, "tools/check_spec.py"], show=True)


def base(source):
    if (ROOT / ".lake").exists():
        raise FileExistsError("use a clean export without .lake")
    report = prepare(source, ROOT / "data")
    save(ROOT / LOGS / "inputs.json", (json.dumps(report, indent=2) + "\n").encode())
    execute("base", LAKE + ["build", "+Classes.N15:deps", "+Gomoku:dynlib", "+Bench.Embed:dynlib"])
    execute("audit-compiler", LEAN + ["-o", ".lake/build/lib/lean/ClassAudit.olean", "ClassAudit.lean"])


def check_axioms(output, theorem, names):
    match = re.findall(rf"'{re.escape(theorem)}' depends on axioms:\s*\[([^\]]*)\]", output)
    expected = ["propext", "Classical.choice", "Quot.sound"]
    expected += [f"Classes.{n}.checked._native.native_decide.ax_1" for n in sorted(names)]
    if len(match) != 1 or [n.strip() for n in match[0].split(",")] != expected:
        raise RuntimeError("Unexpected axiom list for " + theorem)


def check_single(output, name):
    if "Single-class audit only." not in output or "Computation dependencies: 1." not in output:
        raise RuntimeError("Incomplete audit for " + name)
    for declaration in ("checked", "bound"):
        check_axioms(output, f"Classes.{name}.{declaration}", [name])


def audit_single(name):
    output = execute("audit-" + name, LEAN + [f"tools/Audit{name}.lean"], show=True)
    check_single(output, name)


def require_audit(name):
    text = (ROOT / LOGS / f"audit-{name}.log").read_text(encoding="utf8")
    job = json.loads((ROOT / LOGS / f"audit-{name}.log.json").read_bytes())
    check_single(text, name)
    if job["returncode"] != 0 or job["stop_reason"]:
        raise RuntimeError(f"complete {name} and its audit first")


def alone(name):
    observed = {}
    if name == "H9":
        require_audit("N15")
        observed["N15"] = measured(ROOT, "N15")
    times = reference(ROOT)
    # The moment even the lower bound on this sample's scaled total exceeds 50 h, stop.
    weight = times[name] + sum(times[n] for n in observed)
    limit = MAX_CPU * weight / sum(times.values()) - sum(r["cpu_s"] for r in observed.values())
    observed[name] = build(ROOT, name, limit)
    forecast = estimate(times, observed)
    print(f"Projected total {forecast/3600:.3f} CPU hours", flush=True)
    if forecast > MAX_CPU:
        raise RuntimeError("estimated CPU exceeds 50 hours")
    audit_single(name)


def all_classes(cap):
    samples = ("N15", "H9")
    previous = {n: json.loads((ROOT / f"measure/stage5/{n}.json").read_bytes()) for n in samples}
    if any((ROOT / LOGS / f"{n}.json").exists() for n in NAMES):
        raise FileExistsError("the all-class step requires a fresh export and base build")
    run_batch(ROOT, cap, calibration=previous)
    for name in samples:
        audit_single(name)


def finish():
    # Check freshness without giving Lake permission to rerun any long computation here.
    for name in NAMES:
        measured(ROOT, name)
    targets = [f"+Classes.{name}:dynlib" for name in NAMES]
    execute("fresh", LAKE + ["--no-build", "--rehash", "build", *targets])
    execute("upper", LAKE + ["build", "+Upper:dynlib", "Bench", "Pilot", "PackedScan"])
    execute("math", LEAN + ["tools/Audit.lean"], show=True)
    execute("pilot", LEAN + ["tools/NativeAudit.lean"], show=True)
    execute("local", ["lake", "--no-cache", "env", sys.executable, "tools/audit_local.py", "--with-upper"], show=True)
    output = execute("upper-audit", LEAN + ["tools/AuditUpper.lean"], show=True)
    if "upper33 OK." not in output or "'upper33' depends on axioms:" not in output:
        raise RuntimeError("incomplete final audit")
    check_axioms(output, "upper33", NAMES)
    embed, = (ROOT / ".lake/build/lib/lean").glob("*_Bench_Embed.dll")
    dest = ROOT / ".lake/export"
    execute("read-embedded", LEAN + ["--load-dynlib=" + embed.relative_to(ROOT).as_posix(),
                                     "--run", "tools/ReadEmbedded.lean", ".lake/export"])
    report = verify_staged(ROOT / "data", dest)
    save(ROOT / LOGS / "embedded.json", (json.dumps(report, indent=2) + "\n").encode())
    save(ROOT / LOGS / "modules.json", (json.dumps(inventory(ROOT), indent=2) + "\n").encode())
    print("All 35 byte comparisons and dependency checks passed.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="data package root (default: parent of lean/)")
    parser.add_argument("--out", type=Path, help="new build directory, by default a new sibling")
    parser.add_argument("--git-archive", action="store_true", help="export committed HEAD with Git")
    parser.add_argument("--flow-check", action="store_true",
                        help="verify and copy all 35 inputs, build and audit only N15")
    parser.add_argument("--jobs", type=int, default=10, help="parallel class limit, at most 10")
    parser.add_argument("--step", choices=["export", "all", "base", "classes", "finish", "N15", "H9", "rest"],
                        help="default: export and run in the new directory")
    args = parser.parse_args()
    if sys.platform != "win32" or sys.implementation.name != "cpython" or sys.maxsize <= 2**32:
        parser.error("Use 64-bit CPython on native Windows")
    if not 1 <= args.jobs <= 10:
        parser.error("Choose between 1 and 10 jobs")
    if args.step not in (None, "export") and (args.out is not None or args.git_archive):
        parser.error("Use --out or --git-archive at export time only")
    if args.flow_check and args.step not in (None, "all"):
        parser.error("Use --flow-check without a separate step")
    if args.source and args.step not in (None, "base", "all"):
        parser.error("Supply --source to the one-command run or the base step")

    # Resolve before changing directories. An arbitrary --out need not be next
    # to the package's certificates/ directory.
    source = args.source.resolve() if args.source else ROOT.parent
    if args.step in (None, "export"):
        dest = export(args.out.resolve() if args.out else None, args.git_archive)
        if args.step is None:
            cmd = [sys.executable, "-u", "tools/reproduce.py", "--step", "all",
                   "--source", str(source), "--jobs", str(args.jobs)]
            if args.flow_check:
                cmd.append("--flow-check")
            sp.run(cmd, cwd=dest, check=True)
        return

    os.chdir(ROOT)
    use_toolchain()
    steps = ["base", "N15"] if args.flow_check else ["base", "classes", "finish"]
    for step in (steps if args.step == "all" else [args.step]):
        start = time.perf_counter()
        preflight(step)
        if step == "base":
            base(source)
        else:
            verify_staged(ROOT / "data")
            if step == "classes":
                all_classes(args.jobs)
            elif step in ("N15", "H9"):
                alone(step)
            elif step == "rest":
                for sample in ("N15", "H9"):
                    require_audit(sample)
                run_batch(ROOT, args.jobs)
            else:
                finish()
        duration = time.perf_counter() - start
        (ROOT / LOGS / f"{step}.wall").write_text(f"{duration:.6f}\n", encoding="ascii")
        print(f"{step} finished in {duration:.3f} s", flush=True)
    if args.flow_check:
        modules = ROOT / ".lake/build/lib/lean/Classes"
        if {p.stem for p in modules.glob("*.olean")} != {"N15"}:
            raise RuntimeError("Expected N15 as the only compiled class")
        print("Flow check passed. All 35 inputs verified. Only N15 built and audited.", flush=True)


if __name__ == "__main__":
    main()
