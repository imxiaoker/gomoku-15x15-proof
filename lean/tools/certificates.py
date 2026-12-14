"""Verify the archive's 35 local certificates, stage them, or check a Lean readback."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = ROOT / "certificates.sha256"
MANIFEST_SHA256 = "f2acee374499444d9ac3f5525fb21787bbf983224d075389ab3bd07d438676ea"
NAMES = [f"{chr(72+a)}{8+b}" for b in range(1, 8) for a in range(b+1)]


def save(path, data):
    if path.exists():
        if path.read_bytes() != data:
            raise ValueError(f"{path.name} differs. Use a fresh directory.")
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as out:
        out.write(data)


def hashes():
    raw = MANIFEST.read_bytes()
    if sha256(raw).hexdigest() != MANIFEST_SHA256:
        raise ValueError("Unexpected certificates.sha256. Restore the original LF file.")
    records = {}
    for line in raw.decode("ascii").splitlines():
        digest, filename = line.split("  ")
        if filename in records:
            raise ValueError(f"Duplicate certificate entry: {filename}")
        records[filename] = digest
    if set(records) != {name + ".gkpc" for name in NAMES}:
        raise ValueError("Expected exactly the 35 class certificate names")
    return records


def checked(path, digest):
    data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {path.name}")
    return data


def verify_staged(dest, embedded=None):
    """Recheck the actual inputs used by the class modules before each stage."""
    if embedded is not None and dest.resolve() == embedded.resolve():
        raise ValueError("Use a separate directory for Lean exports")
    expected = hashes()
    results = []
    for name in NAMES:
        filename = name + ".gkpc"
        digest = expected[filename]
        data = checked(dest / filename, digest)
        row = {"class": name, "bytes": len(data), "sha256": digest}
        if embedded is not None:
            exported = (embedded / filename).read_bytes()
            if data != exported:
                raise ValueError(f"{name} embedded bytes differ from the staged certificate")
            row["embedded_sha256"] = sha256(exported).hexdigest()
        results.append(row)
    print(f"{len(results)}/35 staged certificates verified, {sum(r['bytes'] for r in results)} bytes"
          + (", embedded bytes identical" if embedded is not None else ""), flush=True)
    return {"manifest_sha256": MANIFEST_SHA256, "classes": results}


def prepare(source, dest):
    folder = source / "certificates" / "classes"
    expected = hashes()
    # Reject a bad or incomplete set before writing the first file. Recheck the
    # exact bytes copied in case an input changed between the two passes.
    for filename, digest in expected.items():
        checked(folder / filename, digest)
    print("35/35 local certificates match certificates.sha256.", flush=True)
    for filename, digest in expected.items():
        save(dest / filename, checked(folder / filename, digest))
    return verify_staged(dest)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--source", type=Path, default=ROOT.parent, help="data package root")
    mode.add_argument("--embedded", type=Path, help="compare Lean exports to staged inputs")
    parser.add_argument("--dest", type=Path, default=ROOT / "data", help="staging directory")
    parser.add_argument("--record", type=Path)
    args = parser.parse_args()
    if args.embedded is None:
        report = prepare(args.source, args.dest)
    else:
        report = verify_staged(args.dest, args.embedded)
    if args.record:
        save(args.record, (json.dumps(report, indent=2) + "\n").encode())
