"""Offline lower-bound build and theorem audits on native Windows."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import shutil
import sys
import time

sys.dont_write_bytecode = True
from reproduce import ROOT, use_toolchain
from win_job import run

LOWER = {"LowerBuild", "LowerCore", "Lower19", "LowerAudit", "Bounds19"}
LIB = Path(".lake/build/lib/lean")
BOARD = "efa90b23aca5f091f14cfdd326e42fed8ec2483d2e297c1374d43502c53a4493"


def export(dest, upper):
    if dest == ROOT or ROOT in dest.parents:
        raise ValueError("Choose a new directory outside the source tree")
    skip = {".git", ".lake", "data", "__pycache__", "runs", "generated", "dist",
            "build", ".pytest_cache", ".venv", "lake-manifest.json.tmp"}

    def ignore(folder, names):
        here = Path(folder)
        omit = skip.intersection(names)
        if upper and here == ROOT:
            omit.update(LOWER)
        if upper and here == ROOT / "tools":
            omit.add("reproduce_lower.py")
        if here == ROOT / "LowerBuild":
            omit.add("lake-manifest.json")
        for name in names:
            p = here / name
            if not p.is_dir() and (p.suffix in {".pyc", ".olean", ".dll", ".exe"} or
                                   (not upper and p.suffix == ".gkpc")):
                omit.add(name)
        return omit

    shutil.copytree(ROOT, dest, ignore=ignore)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True, help="new build directory, or existing lower build for --joint")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--joint", type=Path, metavar="UPPER", help="use an existing upper build, without invoking Lake")
    group.add_argument("--prepare-upper", action="store_true", help="export and scan the upper sources only")
    parser.add_argument("--replay", action="store_true",
                        help="run leanchecker --fresh on BoardResult and Square15, or on Joint with --joint")
    args = parser.parse_args()
    if sys.platform != "win32" or sys.implementation.name != "cpython" or sys.maxsize <= 2**32:
        parser.error("Use 64-bit CPython on native Windows")
    if args.prepare_upper and args.replay:
        parser.error("--prepare-upper only exports and scans sources")
    start = time.perf_counter()
    out = args.out.resolve()
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_GITHASH", "LAKE_HOME"):
        os.environ.pop(var, None)
    use_toolchain()
    tools = Path(os.environ["PATH"].split(os.pathsep)[0])
    if not args.joint:
        export(out, args.prepare_upper)
    lower = out / "LowerBuild" / LIB
    logs = out / "measure/runs"
    peaks = []

    def check(label, exe, *options):
        command = [sys.executable if exe == "python" else str(tools / (exe + ".exe")), *map(str, options)]
        log = logs / (label + ".log")
        print(f"[{label}] {exe}", *options, flush=True)
        stats = run(command, out, log)
        peaks.append(stats["peak_ws_bytes"])
        print(log.read_text(encoding="utf-8", errors="replace"), end="", flush=True)
        if stats["returncode"] != 0 or stats["stop_reason"]:
            raise RuntimeError(f"{label} failed: {stats}")

    if args.prepare_upper:
        check("upper-source", "python", "-B", "tools/check_spec.py")
        print("Upper sources ready. No classes built.")
        return

    if sha256((out / "Lower19/BoardSpec.lean").read_bytes()).hexdigest() != BOARD:
        raise ValueError("BoardSpec.lean digest mismatch")
    check("combined-source", "python", "-B", "LowerAudit/scan.py")
    if args.joint:
        parent = args.joint.resolve() / LIB
        for path in (parent / "Upper.olean", parent / "ClassAudit.olean",
                     lower / "Lower19/Result19.olean", lower / "LowerAudit/Audit19.olean"):
            if not path.is_file():
                raise FileNotFoundError(path)
        target = "Bounds19.Joint"
    else:
        parent = out / LIB
        check("lower-build", "lake", "-d", "LowerBuild", "--no-cache", "-R", "build",
              "+Lower19.Result19", "+Lower19.BoardResult", "+Lower19.Square15")
        target = "Lower19.BoardResult"
    os.environ["LEAN_PATH"] = os.pathsep.join(map(str, (lower, parent)))
    if args.joint:
        (lower / "Bounds19").mkdir(exist_ok=True)
        check("joint", "lean", "-o", lower / "Bounds19/Joint.olean", "Bounds19/Joint.lean")
        check("audit-joint", "lean", "LowerAudit/AuditJoint.lean")
    else:
        (lower / "LowerAudit").mkdir(exist_ok=True)
        check("audit-lower", "lean", "-o", lower / "LowerAudit/Audit19.olean", "LowerAudit/Audit19.lean")
        check("audit-board", "lean", "LowerAudit/AuditBoard.lean")
    if args.replay:
        modules = [target] if args.joint else [target, "Lower19.Square15"]
        for module in modules:
            check("replay-" + module, "leanchecker", "--fresh", "-v", module)
    print(f"{target} passed. Wall time {time.perf_counter() - start:.3f} s. "
          f"Largest process peak working set {max(peaks)} bytes ({max(peaks) / 10**9:.3f} GB).")


if __name__ == "__main__":
    main()
