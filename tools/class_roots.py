#!/usr/bin/env python3
"""Print root stones, root symmetry and SHA-256 of GKPC class certificates.

Usage: python3 tools/class_roots.py [--all] CERT.gkpc [...]

For each file it decodes only the header and the root (the SHA-256 is of the
whole file) and prints one line: label, black stones, white stones, root symmetry, SHA-256.
The label is the white stone if the root is black H8 plus one white stone.
It exits with status 1 if any root is not black H8 plus exactly one white
stone with symmetry 0, the form every class certificate of the proof has.

With --all it also checks that the files form a complete set of classes.  The
eight symmetries of the board fix H8; the images of the files' white stones
under them must cover each of the 224 empty cells, White's possible replies
to H8, and no two files may cover the same cell.  It then prints how many
replies each file covers, and exits with status 1 if a reply is covered by two
files or by none.
"""
import hashlib
import sys

COLS = "ABCDEFGHIJKLMNO"
H8 = 7 * 15 + 7


def label(cell):
    return f"{COLS[cell % 15]}{15 - cell // 15}"


def sym(s, cell):
    """sigma_s of the certificate format (section 2 of the format spec)."""
    r, c, n = cell // 15, cell % 15, 14
    r2, c2 = [(r, c), (c, n - r), (n - r, n - c), (n - c, r), (r, n - c), (n - r, c), (c, r), (n - c, n - r)][s]
    return r2 * 15 + c2


def full_set(classes):
    """classes: list of (path, white cell).  Returns a list of problems."""
    owner, problems = {}, []
    for path, w in classes:
        for v in sorted({sym(s, w) for s in range(8)}):
            if v in owner:
                problems.append(f"reply {label(v)} is covered by {owner[v]} and by {path}")
            else:
                owner[v] = path
    missing = [label(c) for c in range(225) if c != H8 and c not in owner]
    if missing:
        problems.append(f"{len(missing)} replies are covered by no file: {' '.join(missing)}")
    return problems


def main(args):
    check_all = "--all" in args
    paths = [a for a in args if a != "--all"]
    if not paths:
        sys.exit(__doc__)
    bad = 0
    classes = []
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
        if ok:
            classes.append((path, data[19 + nb]))
        print(f"{name:>3}  black={','.join(black) or '-'}  white={','.join(white) or '-'}  "
              f"sym={s0}  sha256={hashlib.sha256(data).hexdigest()}  {path}")
    if check_all:
        if bad:
            print("full set: not checked, some roots are not of the required form", file=sys.stderr)
        else:
            problems = full_set(classes)
            for p in problems:
                print(f"full set: {p}", file=sys.stderr)
            if problems:
                bad = 1
            else:
                sizes = " ".join(f"{label(w)}:{len({sym(s, w) for s in range(8)})}" for _, w in classes)
                print(f"full set: {len(classes)} classes cover the 224 replies to H8 exactly once ({sizes})")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
