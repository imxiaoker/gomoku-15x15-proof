#!/usr/bin/env python3
"""Print root stones, root symmetry and SHA-256 of GKPC class certificates.

Usage: python3 tools/class_roots.py CERT.gkpc [...]

For each file it decodes only the header and the root (the SHA-256 is of the
whole file) and prints one line: label, black stones, white stones, root symmetry, SHA-256.
The label is the white stone if the root is black H8 plus one white stone.
It exits with status 1 if any root is not black H8 plus exactly one white
stone with symmetry 0, the form every class certificate of the proof has.
"""
import hashlib
import sys

COLS = "ABCDEFGHIJKLMNO"


def label(cell):
    return f"{COLS[cell % 15]}{15 - cell // 15}"


def main(paths):
    bad = 0
    for path in paths:
        data = open(path, "rb").read()
        if data[:4] != b"GKPC" or data[5] != 15:
            print(f"{path}: not a 15x15 GKPC certificate", file=sys.stderr)
            bad = 1
            continue
        s0, nb = data[16], data[17]
        black = [label(x) for x in data[18:18 + nb]]
        nw = data[18 + nb]
        white = [label(x) for x in data[19 + nb:19 + nb + nw]]
        ok = black == ["H8"] and len(white) == 1 and s0 == 0
        bad |= not ok
        name = white[0] if ok else "?"
        print(f"{name:>3}  black={','.join(black) or '-'}  white={','.join(white) or '-'}  "
              f"sym={s0}  sha256={hashlib.sha256(data).hexdigest()}  {path}")
    return 1 if bad else 0


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    sys.exit(main(sys.argv[1:]))
