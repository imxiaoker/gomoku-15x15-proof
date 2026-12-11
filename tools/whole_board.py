#!/usr/bin/env python3
"""Join the 35 class certificates into one empty-board certificate (untrusted tooling).

  python3 tools/whole_board.py OUT.gkpc CLASS.gkpc [CLASS.gkpc ...] [--bound B] [--summary S.json]

Each input is an accepted class certificate whose root is black H8 plus one
white stone, Black to move.  The output's root is the empty board, Black to
move.  Node 0 is an M node: black H8, no pass line, no templates, and an
explicit reply for each of the 224 empty cells.  The reply w points at the
root node of the class whose white stone lies in the same orbit as w under
the 8 symmetries (all of which fix H8), with a symmetry s such that the
class root mapped by s is H8 + w.  The classes' nodes follow node 0 in turn,
each class renumbered by a fixed offset; nothing inside a class changes.

Node 0's bound is 2 + the largest class root bound unless --bound is given.
vcf_cap is the largest of the inputs (acceptance is monotone in vcf_cap).
Classes are written in the order of their white stone's cell number, so the
output is the same whatever order the inputs are listed in.

The checkers decide whether the output is a proof; this script is not
trusted.  It refuses inputs that do not cover each of the 224 replies of
White to H8 exactly once.
"""
import argparse
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(HERE), "tools"))
from gkpc_tool import decode, encode, to_label  # noqa: E402

H8 = 7 * 15 + 7
INV = [0, 3, 2, 1, 4, 5, 6, 7]


def sym(s, cell):
    """sigma_s of the certificate format (section 2 of the format spec)."""
    r, c, n = cell // 15, cell % 15, 14
    r2, c2 = [(r, c), (c, n - r), (n - r, n - c), (n - c, r), (r, n - c), (n - r, c), (c, r), (n - c, n - r)][s]
    return r2 * 15 + c2


def header(path):
    """Read node count, root id, root symmetry and root stones without decoding the nodes."""
    with open(path, "rb") as fh:
        head = fh.read(16 + 1 + 1 + 225 + 1 + 225)
    if head[:4] != b"GKPC" or head[4] != 1 or head[5] != 15 or head[6] != 0:
        raise SystemExit(f"{path}: not a GKPC v1 15x15 freestyle certificate")
    nodes = int.from_bytes(head[8:12], "little")
    root = int.from_bytes(head[12:16], "little")
    s0 = head[16]
    nb = head[17]
    black = list(head[18:18 + nb])
    nw = head[18 + nb]
    white = list(head[19 + nb:19 + nb + nw])
    if black != [H8] or len(white) != 1:
        raise SystemExit(f"{path}: root must be black H8 and one white stone")
    return {"path": path, "cap": head[7], "nodes": nodes, "root": root, "s0": s0, "move": white[0]}


def node_bytes(nodes, cap):
    body = encode({"vcf_cap": cap, "root": {"node": 0, "sym": 0, "black": [], "white": []}, "nodes": nodes})
    return body[19:]  # 16-byte header + root symmetry + two zero stone counts


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out")
    ap.add_argument("certs", nargs="+")
    ap.add_argument("--bound", type=int)
    ap.add_argument("--summary")
    a = ap.parse_args()

    classes = sorted((header(p) for p in a.certs), key=lambda h: h["move"])
    orbit_of = {}
    for h in classes:
        # position of the class root node in its own frame: sigma_{s0}^-1 of the root
        h["u"] = sym(INV[h["s0"]], h["move"])
        for s in range(8):
            w = sym(s, h["u"])
            if w in orbit_of and orbit_of[w][0] is not h:
                raise SystemExit(f"{to_label(w)} is covered by two inputs: {orbit_of[w][0]['path']} and {h['path']}")
            orbit_of.setdefault(w, (h, s))
    empty = [c for c in range(225) if c != H8]
    missing = [to_label(c) for c in empty if c not in orbit_of]
    if missing:
        raise SystemExit(f"{len(missing)} White replies to H8 have no class: {' '.join(missing)}")

    offset = 1
    for h in classes:
        h["offset"] = offset
        offset += h["nodes"]
    total = offset
    cap = max(h["cap"] for h in classes)

    # Node 0 comes first but its bound depends on the class root bounds, which
    # are only known after decoding; write a placeholder and patch it at the end.
    top = {"t": "M", "b": 1, "m": "H8",
           "x": {to_label(w): [orbit_of[w][0]["offset"] + orbit_of[w][0]["root"], orbit_of[w][1]] for w in empty}}
    with open(a.out, "wb") as out:
        out.write(b"GKPC" + bytes([1, 15, 0, cap]) + total.to_bytes(4, "little") + (0).to_bytes(4, "little"))
        out.write(bytes([0, 0, 0]))  # root: symmetry 0, no black, no white stones
        out.write(node_bytes([top], cap))
        for h in classes:
            doc = decode(open(h["path"], "rb").read())
            h["bound"] = doc["nodes"][h["root"]]["b"]
            h["label"] = to_label(h["move"])
            for n in doc["nodes"]:
                for ref in n.get("x", {}).values():
                    ref[0] += h["offset"]
            out.write(node_bytes(doc["nodes"], cap))
            del doc
            print(f"{h['label']:>4}  nodes {h['nodes']:>7}  offset {h['offset']:>8}  root bound {h['bound']}", file=sys.stderr)
    bound = a.bound if a.bound is not None else 2 + max(h["bound"] for h in classes)
    if not 1 <= bound <= 225:
        raise SystemExit(f"bound {bound} out of range")
    with open(a.out, "r+b") as out:
        out.seek(16 + 3 + 1)  # node 0: tag byte, then the bound byte
        out.write(bytes([bound]))
    sha = hashlib.sha256()
    with open(a.out, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            sha.update(chunk)

    summary = {
        "certificate": os.path.basename(a.out),
        "sha256": sha.hexdigest(),
        "bytes": os.path.getsize(a.out),
        "nodes": total,
        "root_bound": bound,
        "vcf_cap": cap,
        "classes": [{"class": h["label"], "input": os.path.basename(h["path"]),
                     "input_sha256": hashlib.sha256(open(h["path"], "rb").read()).hexdigest(),
                     "root_bound": h["bound"], "nodes": h["nodes"], "offset": h["offset"],
                     "white_replies": sorted(to_label(w) for w in empty if orbit_of[w][0] is h)}
                    for h in classes],
    }
    if a.summary:
        with open(a.summary, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, ensure_ascii=False, indent=1)
            fh.write("\n")
    print(json.dumps({k: summary[k] for k in ("certificate", "sha256", "bytes", "nodes", "root_bound", "vcf_cap")}))


if __name__ == "__main__":
    main()
