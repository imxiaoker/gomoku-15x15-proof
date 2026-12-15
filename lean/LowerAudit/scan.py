"""Audit the combined source tree without running a checker or compiling Lean."""
from hashlib import sha256
from pathlib import Path
import re
import runpy

ROOT = Path(__file__).resolve().parents[1]
ADDED = {"Lower19", "LowerCore", "LowerBuild", "Bounds19", "LowerAudit"}
ORIGINAL = {"lean-toolchain", "lake-manifest.json", "certificates.sha256",
            "tools/check_spec.py", "tools/certificates.py"}
# Sorted SHA-256 manifest of the 86 Lean sources and five auxiliary files in v2.1.
LOCK = "e72679e448bd30fe7f831dfd0bed2a162560aed30e3690b60fdfd6f6dbb4d83f"
RESULT = "Lower19/Result19.lean"
ENTRY = {
    RESULT: "6c23be6ec6acd27c4d1461d1e9590f34beff5f027571de070081e572ba892a1d",
    "Bounds19/Joint.lean": "ec0d66502352448f87fd9c5c07d30ee43d6de80b725219ab59f3b67ccf5e6205",
}
PROOF = {"LowerCore", "Lower19", "Bounds19"}
EXTRA = re.compile(
    r"\b(?:opaque|partial|implementedBy|macro|syntax|elab|run_cmd|run_tac|"
    r"include_str|ofReduceBool|ofReduceNat|trustCompiler|skipKernelTC|"
    r"addAndCompileNonRec|compileDecl|initialize|builtin_initialize)\b|#eval\b"
)
IMPORT = re.compile(
    r"import (?:Std|Gomoku\.(?:Spec|Threats)|Upper|(?:Lower19|LowerCore)\.\w+)"
)


def digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def scan():
    files = {}
    for path in ROOT.rglob("*.lean"):
        rel = path.relative_to(ROOT)
        if ".lake" in rel.parts or ".git" in rel.parts or rel.parts[:2] == ("measure", "runs"):
            continue
        files[rel.as_posix()] = rel.parts[0]
    old = {key for key, top in files.items() if top not in ADDED}
    manifest = "".join(f"{digest(key)}  {key}\n" for key in sorted(old | ORIGINAL))
    if len(old) != 86 or sha256(manifest.encode("utf8")).hexdigest() != LOCK:
        raise SystemExit("The v2.1 source tree or its auxiliary files have changed")
    original = runpy.run_path(str(ROOT / "tools/check_spec.py"))
    classes = original["CLASSES"]
    spec = digest("Gomoku/Spec.lean")
    if spec != original["FROZEN"]:
        raise SystemExit(f"Specification mismatch: {spec}")
    for tool in ["lean-toolchain", "LowerBuild/lean-toolchain"]:
        if (ROOT / tool).read_text(encoding="ascii").strip() != "leanprover/lean4:v4.36.0":
            raise SystemExit(f"Unexpected toolchain in {tool}")
    failures = []
    if len(classes) != 35 or not set(classes) <= old:
        failures.append("wrong class inventory")
    for key, expected in ENTRY.items():
        if key not in files or digest(key) != expected:
            failures.append(f"{key}: entry source mismatch")
    count = 0
    for key, top in sorted(files.items()):
        body = (ROOT / key).read_text(encoding="utf8")
        if key in classes:
            if body != original["class_body"](Path(key).stem, classes[key]):
                failures.append(f"{key}: class template mismatch")
        elif top == "Classes":
            failures.append(f"{key}: unexpected class source")
        calls = body.count("native_decide")
        count += calls
        if calls != int(key in classes or key == RESULT):
            failures.append(f"{key}: wrong computation count")
        for n, line in enumerate(body.splitlines(), 1):
            if original["BANNED"].search(line):
                failures.append(f"{key}:{n}: forbidden construct")
            if top in PROOF:
                if EXTRA.search(line):
                    failures.append(f"{key}:{n}: unapproved proof construct")
                if line.strip().startswith("import ") and not IMPORT.fullmatch(line.strip()):
                    failures.append(f"{key}:{n}: unexpected proof import")
    if failures or count != 36:
        raise SystemExit("\n".join(failures + [f"Total computation calls: {count}"]))
    print(f"Spec SHA-256 {spec} OK. v2.1 lock OK.")
    print(f"{len(files)} Lean files ({len(old)} original, {len(files) - len(old)} added).")
    print(f"{len(classes)} original class templates, 1 lower entry, {count} native calls. PASS")


if __name__ == "__main__":
    scan()
