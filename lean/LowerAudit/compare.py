"""Compare ASCII rows in the order used by plane19/compare.cjs."""
from hashlib import sha256
from pathlib import Path
import argparse
from itertools import zip_longest

# v2.1, lower-bound/plane19/output/comparison.txt
EXPECTED = {
    "R7": (2460, "4be6ad061635313f6ef1b787c2245198cb50797e8974e29fc6ab348520e56910"),
    "R6": (60156, "69662642ea62045b792156bd882f4b385a2aac5a98be921c1a8cd678d8cdb754"),
    "R5": (815736, "41fc6c36f53590a9668f14eed576dde61e45b0b8daeee3168e609d40c3ee4bfd"),
    "W5": (42295, "4780dd4cf78bd98b53d6a5104882b9c7f6f5624c1613fe249c10c438c19b5c3f"),
    "W4": (5472, "99eb1f6d5d6af2015180143fcfd2a586d175527afd73fd13ddf8d9a697c0c588"),
    "W3": (214, "ebb6ef401aab542d8f7458be6667798d919da0002730734dcc0edb79b543b77d"),
    "W2": (4, "1b7deaeb68a29fc54ee0b422e21f2e1831bdcb233db53e18f8f64fd812fc876a"),
    "opening": (20, None),
}


def read(folder, key):
    data = (folder / (key + ".txt")).read_bytes().replace(b"\r\n", b"\n")
    if not data.isascii() or not data.endswith(b"\n"):
        raise SystemExit(f"{key}: invalid format")
    return sorted(data[:-1].split(b"\n"))


def compare(folder, key, reference):
    count, expected = EXPECTED[key]
    rows = read(folder, key)
    if reference is not None:
        for i, (want, got) in enumerate(zip_longest(read(reference, key), rows)):
            if want != got:
                raise SystemExit(f"{key}[{i}]: expected {want}, got {got}")
    if len(rows) != count:
        raise SystemExit(f"{key}.rows: expected {count}, got {len(rows)}")
    h = sha256()
    for i, row in enumerate(rows):
        if not row or (i and row == rows[i-1]):
            raise SystemExit(f"{key}[{i}]: expected a unique nonempty row, got {row}")
        h.update(row + b"\n")
    if expected and h.hexdigest() != expected:
        raise SystemExit(f"{key}.sha256: expected {expected}, got {h.hexdigest()}")
    print(key, len(rows), h.hexdigest(), "exact match" if reference else "OK")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder", type=Path)
    p.add_argument("key", choices=EXPECTED)
    p.add_argument("reference", nargs="?", type=Path)
    args = p.parse_args()
    compare(args.folder, args.key, args.reference)
