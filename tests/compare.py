#!/usr/bin/env python3
"""Black-box comparison of a checker with the expected outputs in corpus/.

  python3 tests/compare.py --set all|cases|real [--jobs 4] [--out results.jsonl] -- CHECKER [ARGS...]

Runs `CHECKER [ARGS...] FILE` on every corpus file and compares as
section 7.3 of docs/证书格式.md requires:
  * the exit code always;
  * exit 0 (ACCEPT): all 7 lines, byte for byte;
  * exit 1 (REJECT): lines 1-2 byte for byte, and on line 3 the first two
    fields ("REJECT <code>"); the explanation text after them is free;
  * exit 2: the exit code only.
It also checks 7.1: stdout is ASCII and every line ends in a single LF
(no CR).  Exit status 0 when every case matches.

This is only a harness: it holds no checking logic, and passing it is
evidence of agreement, not a proof that any checker is right.
"""
import argparse
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
CORPUS = os.path.join(HERE, "corpus")


def load(which):
    rows = []
    for name in (["cases", "real"] if which == "all" else [which]):
        with open(os.path.join(CORPUS, name + ".jsonl"), encoding="utf-8") as fh:
            rows += [json.loads(line) for line in fh if line.strip()]
    return rows


def compare(row, out, code):
    want, problems = row["stdout"], []
    if code != row["exit"]:
        problems.append(f"exit {code}, expected {row['exit']}")
    try:
        text = out.decode("ascii")
    except UnicodeDecodeError:
        return problems + ["stdout is not ASCII"]
    if "\r" in text:
        problems.append("stdout contains CR (7.1: lines end in LF only)")
    if text and not text.endswith("\n"):
        problems.append("last line does not end in LF")
    got, exp = text.split("\n"), want.split("\n")
    if row["exit"] == 0 and text != want:
        problems.append("ACCEPT output differs")
    elif row["exit"] == 1:
        if got[:2] != exp[:2]:
            problems.append("lines 1-2 differ")
        g3 = got[2].split(" ")[:2] if len(got) > 2 else []
        e3 = exp[2].split(" ")[:2]
        if g3 != e3:
            problems.append(f"line 3 starts {' '.join(g3)!r}, expected {' '.join(e3)!r}")
    return problems


def main():
    argv = sys.argv[1:]
    if "--" not in argv:
        raise SystemExit(__doc__)
    i = argv.index("--")
    ap = argparse.ArgumentParser()
    ap.add_argument("--set", choices=["all", "cases", "real"], default="all")
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--out")
    a = ap.parse_args(argv[:i])
    cmd = argv[i + 1:]
    rows = load(a.set)

    def one(row):
        t0 = time.time()
        p = subprocess.run(cmd + [os.path.join(CORPUS, row["file"])], capture_output=True)
        return row, compare(row, p.stdout, p.returncode), round(time.time() - t0, 3), p.stdout

    bad = []
    results = []
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        for row, problems, secs, out in pool.map(one, rows):
            results.append(dict(file=row["file"], name=row["name"], ok=not problems, problems=problems, secs=secs))
            if problems:
                bad.append((row, problems, out))
    if a.out:
        with open(a.out, "w", encoding="utf-8", newline="\n") as fh:
            for r in results:
                fh.write(json.dumps(r, ensure_ascii=False) + "\n")
    for row, problems, out in bad[:40]:
        print(f"MISMATCH {row['file']} ({row['name']}): {'; '.join(problems)}")
        print("  expected: " + " | ".join(row["stdout"].rstrip("\n").split("\n")[2:3] + row["stdout"].rstrip("\n").split("\n")[-1:]))
        print("  got:      " + " | ".join(out.decode("ascii", "replace").rstrip("\n").split("\n")[2:3]
                                         + out.decode("ascii", "replace").rstrip("\n").split("\n")[-1:]))
    total = sum(r["secs"] for r in results)
    print(f"{len(rows) - len(bad)}/{len(rows)} match ({a.set}); checker time {total:.1f} s")
    return 0 if not bad else 1


if __name__ == "__main__":
    sys.exit(main())
