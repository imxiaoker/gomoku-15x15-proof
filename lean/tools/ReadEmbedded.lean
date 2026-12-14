import Upper

-- Export values from the built modules, without re-reading the input files.
set_option maxHeartbeats 0
private def embedded : List (String × (Unit → ByteArray)) := [
  ("H9", fun _ => Classes.H9.cert),
  ("I9", fun _ => Classes.I9.cert),
  ("H10", fun _ => Classes.H10.cert),
  ("I10", fun _ => Classes.I10.cert),
  ("J10", fun _ => Classes.J10.cert),
  ("H11", fun _ => Classes.H11.cert),
  ("I11", fun _ => Classes.I11.cert),
  ("J11", fun _ => Classes.J11.cert),
  ("K11", fun _ => Classes.K11.cert),
  ("H12", fun _ => Classes.H12.cert),
  ("I12", fun _ => Classes.I12.cert),
  ("J12", fun _ => Classes.J12.cert),
  ("K12", fun _ => Classes.K12.cert),
  ("L12", fun _ => Classes.L12.cert),
  ("H13", fun _ => Classes.H13.cert),
  ("I13", fun _ => Classes.I13.cert),
  ("J13", fun _ => Classes.J13.cert),
  ("K13", fun _ => Classes.K13.cert),
  ("L13", fun _ => Classes.L13.cert),
  ("M13", fun _ => Classes.M13.cert),
  ("H14", fun _ => Classes.H14.cert),
  ("I14", fun _ => Classes.I14.cert),
  ("J14", fun _ => Classes.J14.cert),
  ("K14", fun _ => Classes.K14.cert),
  ("L14", fun _ => Classes.L14.cert),
  ("M14", fun _ => Classes.M14.cert),
  ("N14", fun _ => Classes.N14.cert),
  ("H15", fun _ => Classes.H15.cert),
  ("I15", fun _ => Classes.I15.cert),
  ("J15", fun _ => Classes.J15.cert),
  ("K15", fun _ => Classes.K15.cert),
  ("L15", fun _ => Classes.L15.cert),
  ("M15", fun _ => Classes.M15.cert),
  ("N15", fun _ => Classes.N15.cert),
  ("O15", fun _ => Classes.O15.cert)]

def main (args : List String) : IO Unit := do
  let dir :: selected := args
    | throw (IO.userError "expected output directory and optional class names")
  for name in selected do
    unless embedded.any (fun pair => pair.1 == name) do
      throw (IO.userError s!"unknown class {name}")
  IO.FS.createDirAll dir
  for (name, getBytes) in embedded do
    if selected.isEmpty || selected.contains name then
      let path := System.FilePath.mk dir / (name ++ ".gkpc")
      if ← path.pathExists then
        throw (IO.userError s!"export already exists for {name}")
      let bytes := getBytes ()
      IO.FS.writeBinFile path bytes
      IO.println s!"{name} {bytes.size} bytes"
