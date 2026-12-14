"""Verify the reviewed specification and reject untrusted Lean source constructs."""
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "Gomoku/Spec.lean"
FROZEN = "4419be1ce9a9b7bd178016592adeee611db4be79e51c0c5191cf81b71fa9a0ec"
BANNED = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|implemented_by|extern|sorryAx|admitAx|"
    r"nativeEqTrue|axiomDecl|addDecl|addAndCompile|bv_decide)\b|\+\s*native\b"
)
CLASSES = {
    f"Classes/{chr(65+c)}{15-r}.lean": (r, c)
    for r in range(7) for c in range(7, 15-r)
}

def class_body(name, w):
    """The complete class module is small enough to check, including its imports."""
    return f'''import Gomoku.Checker
import Bench.Embed

namespace Classes.{name}
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/{name}.gkpc"

#time theorem checked : verifiedCheck {w} cert = true := by
  exact decide_eq_true (show checkClass {w} cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot {w}) d :=
  verifiedClass_bound checked

end Classes.{name}
'''

def check():
    digest = sha256(SPEC.read_bytes()).hexdigest()
    if digest != FROZEN:
        raise SystemExit(f"Frozen specification mismatch: {digest}")
    if (ROOT / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.36.0":
        raise SystemExit("Unexpected Lean toolchain")
    failures = []
    count = 0
    found = set()
    for path in sorted(ROOT.rglob("*.lean")):
        name = path.relative_to(ROOT)
        if name.parts[0] in (".lake", ".git") or name.parts[:2] == ("measure", "runs"):
            continue
        count += 1
        source = path.read_text(encoding="utf8")
        key = name.as_posix()
        if key in CLASSES:
            found.add(key)
            if source != class_body(path.stem, CLASSES[key]):
                failures.append(f"{key}: class source mismatch")
        elif name.parts[0] == "Classes":
            failures.append(f"{key}: unexpected class file")
        if source.count("native_decide") != int(key in CLASSES):
            failures.append(f"{key}: wrong native tactic count")
        for n, line in enumerate(source.splitlines(), 1):
            if BANNED.search(line):
                failures.append(f"{key}:{n}")
    if found != set(CLASSES) or len(found) != 35:
        failures.append(f"missing modules: {sorted(set(CLASSES) - found)}")
    if failures:
        raise SystemExit("Forbidden Lean source construct in " + ", ".join(failures))
    print(f"Spec SHA-256 {digest} OK. Source scan OK ({count} Lean files, 35 class modules, 35 native calls).")

if __name__ == "__main__":
    check()
