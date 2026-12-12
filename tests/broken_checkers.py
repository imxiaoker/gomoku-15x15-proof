#!/usr/bin/env python3
"""Six deliberately broken copies of the Python checker, and the corpus cases that catch them.

  python3 tests/broken_checkers.py [--jobs 4]

Each entry below replaces one line or expression of
checkers/checker-py/gkpc_check.py by a plausible misreading of the rules or
of the certificate specification.  For each, the script writes the broken
copy to a temporary directory, runs it on the generated cases of the test
corpus (corpus/cases.jsonl) and compares as tests/compare.py does.  A broken
copy is caught if at least one case differs from the expected output.  The
script lists the catching cases and exits with status 0 only if every copy
is caught.

This shows that the corpus can tell these six errors apart from the correct
checker; it says nothing about errors not on the list.
"""
import argparse
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from compare import CORPUS, compare, load  # noqa: E402

CHECKER = os.path.join(HERE, "..", "checkers", "checker-py", "gkpc_check.py")

BROKEN = [
    # (name, original text, replacement): each must occur exactly once
    ("R(L) without the final five points",
     "            relevant |= fives\n", "            pass\n"),
    ("White four points only before the first line move",
     "        relevant |= x.four_cells(WHITE)\n",
     "        relevant |= x.four_cells(WHITE) if i == 0 else set()\n"),
    ("unsigned budget arithmetic",
     "        if node.bound > budget:", "        if node.bound > budget % (1 << 32):"),
    ("template success reused for every reply",
     "            if any(self.default_ok(board, w, t, budget) for t in node.defaults):",
     "            if node.defaults and (getattr(self, '_ok', None) or "
     "self.__dict__.setdefault('_ok', any(self.default_ok(board, w, t, budget) for t in node.defaults))):"),
    ("explicit cells checked before the scan",
     "        for w in range(CELLS):",
     "        if any(board.cell[c] != EMPTY for c in children):\n"
     "            raise Reject(\"E_NOTEMPTY\", \"pre-scan\")\n        for w in range(CELLS):"),
    ("magic compared byte by byte",
     '    if bytes(rd.u8() for _ in range(4)) != b"GKPC":',
     '    if any(rd.u8() != ch for ch in b"GKPC"):'),
]


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--jobs", type=int, default=4)
    a = ap.parse_args()
    with open(CHECKER, encoding="utf-8") as fh:
        src = fh.read()
    rows = load("cases")
    work = tempfile.mkdtemp(prefix="broken-checkers-")
    missed = 0
    try:
        for k, (name, old, new) in enumerate(BROKEN, 1):
            n = src.count(old)
            if n != 1:
                raise SystemExit(f"[{k}] {name}: the original text occurs {n} times in the checker, expected once")
            path = os.path.join(work, f"broken{k}.py")
            with open(path, "w", encoding="utf-8", newline="\n") as fh:
                fh.write(src.replace(old, new))

            def one(row):
                p = subprocess.run([sys.executable, path, os.path.join(CORPUS, row["file"])], capture_output=True)
                return row, compare(row, p.stdout, p.returncode)

            with ThreadPoolExecutor(max_workers=a.jobs) as pool:
                caught = [row["file"] for row, problems in pool.map(one, rows) if problems]
            if caught:
                shown = ", ".join(caught[:5]) + (f" and {len(caught) - 5} more" if len(caught) > 5 else "")
                print(f"[{k}] {name}: caught by {len(caught)} of {len(rows)} cases ({shown})")
            else:
                missed += 1
                print(f"[{k}] {name}: NOT CAUGHT by any of {len(rows)} cases")
    finally:
        shutil.rmtree(work, ignore_errors=True)
    print(f"{len(BROKEN) - missed}/{len(BROKEN)} broken copies caught")
    return 0 if not missed else 1


if __name__ == "__main__":
    sys.exit(main())
