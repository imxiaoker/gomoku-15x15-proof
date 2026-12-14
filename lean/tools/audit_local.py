"""Run with lake env python tools/audit_local.py after building Gomoku Pilot PackedScan."""
import argparse
import os
import sys
from pathlib import Path
import subprocess
import tempfile

from check_spec import check

MODULES = ("CheckGKPC", "ReadGKPC", "ScanRate", "LayerRate", "tools.Scan", "tools.Audit")

# Each executable defines its own main. Import one unchanged compiled module at a time.
AUDIT = """import MODULE
import Lean.Util.CollectAxioms
import Lean.Elab.Command

set_option maxHeartbeats 0 in
run_cmd do
  let env ← Lean.getEnv
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let mut names : Array Lean.Name := #[]
  let mut count : Nat := 0
  let mut anchor := false
  for (n, ci) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[i.toNat]! == `MODULE do continue
    count := count + 1
    if n == `ANCHOR then anchor := true
    if let .axiomInfo _ := ci then throwError m!"unexpected declaration {n}"
    unless ci.isTheorem do continue
    for dep in ← Lean.collectAxioms n do
      unless allowed.contains dep do throwError m!"unexpected dependency {dep} in {n}"
    names := names.push n
  unless anchor do throwError "missing declaration ANCHOR from MODULE"
  Lean.logInfo m!"MODULE declarations: {count}, local theorems checked: {names.size} {names.qsort Lean.Name.lt}"
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-upper", action="store_true", help="also check tools.ReadEmbedded after Upper")
    modules = MODULES + (("tools.ReadEmbedded",) if parser.parse_args().with_upper else ())
    check()
    sys.stdout.flush()
    with tempfile.TemporaryDirectory(dir=Path(".lake").resolve()) as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + os.environ["LEAN_PATH"])
        for module in modules:
            path = Path(*module.split("."))
            out = Path(tmp) / path.with_suffix(".olean")
            out.parent.mkdir(exist_ok=True)
            cmd = ["lean", "-o", str(out), str(path.with_suffix(".lean"))]
            result = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if result.returncode:
                raise SystemExit(result.stdout.decode("utf8", "replace"))
            name = "openingLive" if module == "tools.Audit" else "main"
            code = AUDIT.replace("MODULE", module).replace("ANCHOR", name)
            subprocess.run(["lean", "--stdin"], input=code.encode("utf8"), env=env, check=True)


if __name__ == "__main__":
    main()
