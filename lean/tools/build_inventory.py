"""Summarize the module builds, without timestamps, private paths or machine identifiers."""
import json
from pathlib import Path
import re
from certificates import NAMES

LOGS = Path("measure/runs")


def inventory(root):
    folder = root / ".lake/build/lib"
    modules = folder / "lean"
    logs = root / LOGS
    entries = {}
    for tag in ["base", *NAMES, "upper"]:
        text = (logs / f"{tag}.log").read_text(encoding="utf8")
        for name, facet, duration in re.findall(r"Built ([\w.]+)(?::([\w.]+))? \(([^)\n]+)\)", text):
            key = facet or "lean"
            entry = entries.setdefault(name, {})
            if key in entry:
                raise ValueError(f"duplicated timing {name}:{key}")
            entry[key] = duration

    # An auxiliary target can have finished before the first aggregate link failed.
    first = logs / "upper-initial.log"
    if first.is_file() and "PackedScan" not in entries:
        match = re.search(r"Built PackedScan \(([^)\n]+)\)", first.read_text(encoding="utf8"))
        if match:
            entries["PackedScan"] = {"lean": match[1]}
    compiler = json.loads((logs / "audit-compiler.log.json").read_bytes())
    entries["ClassAudit"] = {"standalone_wall_s": compiler["wall_s"]}
    rows = []
    for olean in sorted(modules.rglob("*.olean")):
        module = ".".join(olean.relative_to(modules).with_suffix("").parts)
        dll = modules / ("gomoku_x2dlean_" + module.replace(".", "_") + ".dll")
        stages = entries.pop(module)
        if dll.is_file() != ("dynlib" in stages):
            raise ValueError(f"inconsistent library build for {module}")
        rows.append(dict(module=module, lake_times=stages, olean_bytes=olean.stat().st_size,
                         dll_bytes=dll.stat().st_size if dll.is_file() else None))
    if {r["module"] for r in rows if r["module"].startswith("Classes.")} != {"Classes." + n for n in NAMES}:
        raise ValueError("incomplete class module inventory")
    shared = {f.name: f.stat().st_size for f in sorted(folder.glob("*.dll"))}
    return dict(modules=rows, shared_bytes=shared, other_lake_targets=entries)


if __name__ == "__main__":
    result = inventory(Path.cwd())
    (LOGS / "modules.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")
    print(f'{len(result["modules"])} module records')
