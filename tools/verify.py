#!/usr/bin/env python3
"""Check the whole proof with one command.

  python3 tools/verify.py [--checker rust|c|python] [--checker-cmd CMD]
                          [--jobs N] [--work DIR] [--keep-empty FILE]
                          [--skip-integrity]

It does, in order:

  1. integrity: every file listed in SHA256SUMS has the SHA-256 given there;
  2. the class certificates: the root of each file in certificates/classes/
     must be Black H8 plus one White stone, Black to move, and the White
     stones of the files must cover White's 224 replies to H8 exactly once
     under the eight symmetries of the board (as tools/class_roots.py --all);
  3. the checker on each class certificate: exit status 0, and an output
     identical byte for byte to certificates/expected/<class>.txt;
  4. the empty-board certificate, built with tools/whole_board.py: its
     SHA-256 must be the one on the first line of
     certificates/expected/empty-board.txt, and the checker's output on it
     must be identical to that file;
  5. the verdict, read from the checker's own output on the empty-board
     certificate: line 3 must say that the root is the empty board with
     Black to move, and the last line gives the proved bound.

Checkers:
  rust    checkers/checker-3, built with cargo if it is not built yet (default)
  c       checkers/checker-c, compiled with gcc or cc into the work folder
  python  checkers/checker-py with this Python interpreter (1-4 hours per
          class; not practical for the empty-board certificate)
  --checker-cmd "CMD ARGS"  any other command; the certificate path is
          appended as the last argument

Only the checker decides what is proved.  This script runs it, compares its
output with the expected files and prints what the output says; it contains
no checking logic of its own and does not need to be trusted.

Exit status: 0 = verified, 1 = a check failed, 2 = the checker could not be
built or run, 3 = the class certificates passed but the empty-board step was
not run (Python checker).
"""
import argparse
import hashlib
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CLASSES = os.path.join(ROOT, "certificates", "classes")
EXPECTED = os.path.join(ROOT, "certificates", "expected")
COLS = "ABCDEFGHIJKLMNO"
H8 = 7 * 15 + 7
EXE = ".exe" if os.name == "nt" else ""
LIST = "\n    "  # separator of the lines of a failure message


class Failed(Exception):
    pass


class NoChecker(Exception):
    pass


def say(msg=""):
    print(msg, flush=True)


def label(cell):
    return f"{COLS[cell % 15]}{15 - cell // 15}"


def sym(s, cell):
    """sigma_s of the certificate format (section 2 of docs/certificate-format.md)."""
    r, c, n = cell // 15, cell % 15, 14
    r2, c2 = [(r, c), (c, n - r), (n - r, n - c), (n - c, r), (r, n - c), (n - r, c), (c, r), (n - c, n - r)][s]
    return r2 * 15 + c2


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def rel(path):
    return os.path.relpath(path, ROOT).replace(os.sep, "/")


# ---- 1. integrity -------------------------------------------------------------

def check_integrity():
    sums = os.path.join(ROOT, "SHA256SUMS")
    if not os.path.isfile(sums):
        raise Failed("SHA256SUMS is missing")
    bad, count = [], 0
    with open(sums, encoding="utf-8") as fh:
        for line in fh:
            line = line.rstrip("\n")
            if not line:
                continue
            want, name = line.split("  ", 1)
            path = os.path.join(ROOT, *name.split("/"))
            count += 1
            if not os.path.isfile(path):
                bad.append(f"missing: {name}")
            elif sha256_file(path) != want:
                bad.append(f"changed: {name}")
    if bad:
        raise Failed("integrity check failed:" + LIST + LIST.join(bad[:20]))
    say(f"  {count} files match SHA256SUMS")


# ---- 2. class roots and the full set ----------------------------------------------

def class_roots():
    names = sorted(f for f in os.listdir(CLASSES) if f.endswith(".gkpc"))
    if not names:
        raise Failed("no class certificates in certificates/classes/")
    classes, problems = [], []
    for name in names:
        path = os.path.join(CLASSES, name)
        with open(path, "rb") as fh:
            head = fh.read(16 + 2 + 225 + 1 + 225)
        if head[:4] != b"GKPC" or head[5] != 15:
            problems.append(f"{name}: not a 15x15 GKPC certificate")
            continue
        s0, nb = head[16], head[17]
        black = list(head[18:18 + nb])
        nw = head[18 + nb]
        white = list(head[19 + nb:19 + nb + nw])
        if s0 != 0 or black != [H8] or len(white) != 1:
            problems.append(f"{name}: root is not Black H8 plus one White stone with symmetry 0")
            continue
        if name != label(white[0]) + ".gkpc":
            problems.append(f"{name}: the White stone of its root is {label(white[0])}")
            continue
        classes.append((name[:-5], white[0], path))
    owner = {}
    for name, w, _ in classes:
        for v in sorted({sym(s, w) for s in range(8)}):
            if v in owner:
                problems.append(f"reply {label(v)} is covered by both {owner[v]} and {name}")
            owner.setdefault(v, name)
    missing = [label(c) for c in range(225) if c != H8 and c not in owner]
    if missing:
        problems.append(f"{len(missing)} replies to H8 are covered by no class: {' '.join(missing)}")
    if problems:
        raise Failed("class roots:" + LIST + LIST.join(problems))
    say(f"  {len(classes)} class certificates; their roots are Black H8 plus one White stone,"
        f" and they cover the 224 replies to H8 exactly once")
    return classes


# ---- checker ---------------------------------------------------------------------

def find_checker(a, work):
    """Return (name, command list)."""
    if a.checker_cmd:
        return "custom", shlex.split(a.checker_cmd, posix=(os.name != "nt"))
    if a.checker == "python":
        return "python", [sys.executable, os.path.join(ROOT, "checkers", "checker-py", "gkpc_check.py")]
    if a.checker == "rust":
        crate = os.path.join(ROOT, "checkers", "checker-3")
        exe = os.path.join(crate, "target", "release", "gkpc-check3" + EXE)
        if not os.path.isfile(exe):
            if not shutil.which("cargo"):
                raise NoChecker("the Rust checker is not built and cargo is not on the PATH;"
                                 " see VERIFY.md, or use --checker c")
            cmd = ["cargo", "build", "--release", "--offline", "--locked"]
            say(f"  building the Rust checker: (cd checkers/checker-3 && {' '.join(cmd)})")
            if subprocess.run(cmd, cwd=crate).returncode or not os.path.isfile(exe):
                raise NoChecker("building the Rust checker failed")
        return "rust", [exe]
    if a.checker == "c":
        cc = shutil.which("gcc") or shutil.which("cc")
        if not cc:
            raise NoChecker("no C compiler (gcc or cc) on the PATH; see VERIFY.md, or use --checker rust")
        exe = os.path.join(work, "gkpc_check" + EXE)
        cmd = [cc, "-std=gnu11", "-O2", "-o", exe, os.path.join(ROOT, "checkers", "checker-c", "gkpc_check.c")]
        say(f"  compiling the C checker: {os.path.basename(cc)} -std=gnu11 -O2")
        if subprocess.run(cmd).returncode or not os.path.isfile(exe):
            raise NoChecker("compiling the C checker failed")
        return "c", [exe]
    raise NoChecker(f"unknown checker {a.checker}")


def run_checker(cmd, path):
    t = time.time()
    try:
        r = subprocess.run(cmd + [path], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    except OSError as err:
        raise NoChecker(f"cannot run the checker {cmd[0]}: {err}")
    return r.returncode, r.stdout, r.stderr, time.time() - t


def compare(name, path, expected_path, code, out, err):
    """Return the parsed output lines, or raise Failed."""
    if not os.path.isfile(expected_path):
        raise Failed(f"{name}: {rel(expected_path)} is missing")
    with open(expected_path, "rb") as fh:
        want = fh.read()
    if code != 0:
        detail = (out + err).decode("ascii", "replace").strip().splitlines()
        raise Failed(f"{name}: the checker exited with status {code}: {' | '.join(detail[-3:])}")
    if out != want:
        raise Failed(f"{name}: the checker's output differs from {rel(expected_path)}")
    lines = out.decode("ascii").split("\n")
    if len(lines) != 8 or lines[7] != "" or not lines[6].startswith("ACCEPT root_bound="):
        raise Failed(f"{name}: unexpected output format")
    if lines[0] != "sha256 " + sha256_file(path):
        raise Failed(f"{name}: the checker reports a different SHA-256 from the file's")
    return lines


# ---- main -------------------------------------------------------------------------

def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(errors="replace")  # file names in messages may not fit a Windows code page
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0],
                                 epilog="See the docstring of this file and VERIFY.md for details.")
    ap.add_argument("--checker", choices=("rust", "c", "python"), default="rust")
    ap.add_argument("--checker-cmd", help="any other checker command; the certificate path is appended")
    ap.add_argument("--jobs", type=int, default=1, help="class certificates checked at the same time (default 1)")
    ap.add_argument("--work", help="folder for the empty-board certificate and a compiled checker"
                                   " (default: a temporary folder, removed at the end)")
    ap.add_argument("--keep-empty", metavar="FILE", help="keep the empty-board certificate under this name")
    ap.add_argument("--skip-integrity", action="store_true", help="do not check SHA256SUMS")
    a = ap.parse_args()

    work = os.path.abspath(a.work) if a.work else tempfile.mkdtemp(prefix="gomoku-verify-")
    os.makedirs(work, exist_ok=True)
    start = time.time()
    try:
        return verify(a, work)
    except Failed as err:
        say(f"\nNOT VERIFIED: {err}")
        return 1
    except NoChecker as err:
        say(f"\nCHECKER NOT AVAILABLE: {err}")
        return 2
    finally:
        say(f"\n(total {time.time() - start:.0f} s)")
        if not a.work:
            shutil.rmtree(work, ignore_errors=True)


def verify(a, work):
    say("1. Integrity")
    if a.skip_integrity:
        say("  skipped (--skip-integrity)")
    else:
        check_integrity()

    say("2. Class certificates")
    classes = class_roots()

    say("3. Checker on each class certificate")
    name, cmd = find_checker(a, work)
    say(f"  checker: {name} ({' '.join(os.path.basename(c) for c in cmd)})")
    bounds = {}

    def one(c):
        cls, _, path = c
        return cls, path, run_checker(cmd, path)

    with ThreadPoolExecutor(max_workers=max(1, a.jobs)) as pool:
        futures = [pool.submit(one, c) for c in classes]
        try:
            for f in futures:
                cls, path, (code, out, err, secs) = f.result()
                lines = compare(cls, path, os.path.join(EXPECTED, cls + ".txt"), code, out, err)
                if not lines[2].startswith("root side=black black=1 white=1 "):
                    raise Failed(f"{cls}: line 3 of the output does not show Black H8 plus one White stone")
                bounds[cls] = int(lines[6].split("=", 1)[1])
                say(f"  {cls:>3}  ACCEPT root_bound={bounds[cls]}  output as expected  ({secs:.0f} s)")
        except BaseException:
            for f in futures:
                f.cancel()  # checks already running finish; the others do not start
            raise
    worst = max(bounds.values())
    say(f"  all {len(bounds)} accepted; largest class root bound {worst}")

    if name == "python":
        say("\nThe empty-board step is not practical with CPython; run this script again with"
            " --checker rust or c to finish.")
        return 3

    say("4. Empty-board certificate")
    empty = os.path.abspath(a.keep_empty) if a.keep_empty else os.path.join(work, "empty-board.gkpc")
    exp_path = os.path.join(EXPECTED, "empty-board.txt")
    if not os.path.isfile(exp_path):
        raise Failed(f"{rel(exp_path)} is missing")
    with open(exp_path, "rb") as fh:
        exp_sha = fh.read().split(b"\n", 1)[0].decode("ascii")
    t = time.time()
    r = subprocess.run([sys.executable, os.path.join(ROOT, "tools", "whole_board.py"), empty]
                       + [p for _, _, p in classes], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    if r.returncode:
        raise Failed("tools/whole_board.py failed: " + r.stderr.decode("utf-8", "replace").strip()[-500:])
    got = sha256_file(empty)
    say(f"  built with tools/whole_board.py in {time.time() - t:.0f} s: {os.path.getsize(empty):,} bytes,"
        f" sha256 {got}")
    if exp_sha != "sha256 " + got:
        raise Failed(f"the empty-board certificate's SHA-256 differs from the first line of {rel(exp_path)}")
    say("  running the checker on it (Rust: about 10-20 minutes and 5 GB of memory; C: about 1 hour)")
    code, out, err, secs = run_checker(cmd, empty)
    lines = compare("empty board", empty, exp_path, code, out, err)
    say(f"  {lines[6]}  output as expected  ({secs:.0f} s)")

    say("5. Verdict")
    if not lines[2].startswith("root side=black black=0 white=0 "):
        raise Failed("line 3 of the output does not show the empty board with Black to move")
    bound = int(lines[6].split("=", 1)[1])
    say(f"  checker output, line 3: {lines[2]}")
    say(f"  checker output, line 7: {lines[6]}")
    say(f"\nVERIFIED with the {name} checker. The empty-board certificate (sha256 {got}) is accepted with")
    say(f"root_bound={bound}: by the soundness theorem of the rules document in docs/, Black, moving first")
    say(f"on the empty 15x15 board, can force five or more in a row within {bound} plies against every defence.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
