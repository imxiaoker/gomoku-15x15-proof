#!/usr/bin/env python3
"""Encode, decode and inspect GKPC v1 certificates (untrusted tooling).

tools/whole_board.py uses it to read and write certificates.  It contains
no checking logic and no checker imports it.

JSON form (spec section 6):
  {"gkpc": 1, "vcf_cap": 10,
   "root": {"black": ["H8", ...], "white": [...], "node": 0, "sym": 0},
   "nodes": [{"t": "M", "b": 9, "m": "J10", "line": ["K11"], "def": [["F8", ["G9"], [["E7", []]]]],
              "x": {"G7": [1, 0]}},
             {"t": "V", "b": 5},
             {"t": "W", "b": 22, "line": [...], "x": {...}}]}
Cells may be labels ("H8") or integers (row-major index from the top-left).

  python3 tools/gkpc_tool.py encode IN.json OUT.gkpc
  python3 tools/gkpc_tool.py decode IN.gkpc OUT.json
"""
import json
import sys

COLS = "ABCDEFGHIJKLMNO"
TAGS = {"M": 1, "V": 2, "W": 3}
NAMES = {v: k for k, v in TAGS.items()}


def to_cell(x):
    if isinstance(x, int):
        return x
    x = x.strip().upper()
    if x.isdigit():
        return int(x)
    col = COLS.index(x[0])
    row = 15 - int(x[1:])
    if not (0 <= row < 15):
        raise ValueError(f"bad label {x}")
    return row * 15 + col


def to_label(cell):
    return COLS[cell % 15] + str(15 - cell // 15)


def _varint(value):
    out = bytearray()
    while True:
        byte = value & 0x7F
        value >>= 7
        if value:
            out.append(byte | 0x80)
        else:
            out.append(byte)
            return bytes(out)


def _templates(out, items):
    """Default templates: [move, line, [sub-templates...]] (line/subs optional)."""
    out.append(len(items))
    for d in items:
        d = list(d) if isinstance(d, (list, tuple)) else [d]
        move, line, subs = d[0], d[1] if len(d) > 1 else [], d[2] if len(d) > 2 else []
        out.append(to_cell(move))
        out.append(len(line))
        out += bytes(to_cell(c) for c in line)
        _templates(out, subs)


def encode(doc):
    """JSON-like dict -> bytes.  Raises on malformed input only where needed."""
    out = bytearray(b"GKPC")
    out += bytes([1, 15, 0, int(doc.get("vcf_cap", 10))])
    nodes = doc["nodes"]
    root = doc["root"]
    out += len(nodes).to_bytes(4, "little")
    out += int(root.get("node", 0)).to_bytes(4, "little")
    out.append(int(root.get("sym", 0)))
    for colour in ("black", "white"):
        cells = [to_cell(c) for c in root.get(colour, [])]
        out.append(len(cells))
        out += bytes(cells)
    for n in nodes:
        tag = TAGS[n["t"]]
        out += bytes([tag, int(n["b"])])
        if tag == 2:
            continue
        if tag == 1:
            out.append(to_cell(n["m"]))
        line = [to_cell(c) for c in n.get("line", [])]
        out.append(len(line))
        out += bytes(line)
        _templates(out, n.get("def", []))
        x = sorted((to_cell(k), v) for k, v in n.get("x", {}).items())
        cells = [c for c, _ in x]
        if len(set(cells)) != len(cells):
            raise ValueError("the same cell appears twice in an explicit table (label and number?)")
        out.append(len(x))
        for cell, ref in x:
            child, sym = (ref, 0) if isinstance(ref, int) else (ref[0], ref[1] if len(ref) > 1 else 0)
            out.append(cell)
            out += _varint(child * 8 + sym)
    return bytes(out)


def decode(data):
    """bytes -> JSON-like dict (assumes a well-formed file)."""
    pos = 0

    def u8():
        nonlocal pos
        v = data[pos]
        pos += 1
        return v

    def u32():
        nonlocal pos
        v = int.from_bytes(data[pos:pos + 4], "little")
        pos += 4
        return v

    def varint():
        value = shift = 0
        while True:
            b = u8()
            value |= (b & 0x7F) << shift
            shift += 7
            if not b & 0x80:
                return value

    assert data[:4] == b"GKPC"
    pos = 4
    _version, _size, _rule, cap = u8(), u8(), u8(), u8()
    count, root_id, root_sym = u32(), u32(), u8()
    black = [to_label(u8()) for _ in range(u8())]
    white = [to_label(u8()) for _ in range(u8())]
    nodes = []
    for _ in range(count):
        tag, bound = u8(), u8()
        n = {"t": NAMES[tag], "b": bound}
        if tag != 2:
            if tag == 1:
                n["m"] = to_label(u8())
            line = [to_label(u8()) for _ in range(u8())]
            if line:
                n["line"] = line
            def templates():
                items = []
                for _ in range(u8()):
                    dm = to_label(u8())
                    dl = [to_label(u8()) for _ in range(u8())]
                    subs = templates()
                    items.append([dm, dl, subs] if subs else [dm, dl])
                return items

            defaults = templates()
            if defaults:
                n["def"] = defaults
            x = {}
            for _ in range(u8()):
                cell = u8()
                ref = varint()
                x[to_label(cell)] = [ref >> 3, ref & 7]
            if x:
                n["x"] = x
        nodes.append(n)
    return {"gkpc": 1, "vcf_cap": cap,
            "root": {"black": black, "white": white, "node": root_id, "sym": root_sym},
            "nodes": nodes}


def main(argv):
    if len(argv) != 4 or argv[1] not in ("encode", "decode"):
        print(__doc__)
        return 2
    if argv[1] == "encode":
        with open(argv[2], encoding="utf-8") as fh:
            doc = json.load(fh)
        with open(argv[3], "wb") as fh:
            fh.write(encode(doc))
    else:
        with open(argv[2], "rb") as fh:
            doc = decode(fh.read())
        with open(argv[3], "w", encoding="utf-8") as fh:
            json.dump(doc, fh, ensure_ascii=False, indent=1)
            fh.write("\n")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
