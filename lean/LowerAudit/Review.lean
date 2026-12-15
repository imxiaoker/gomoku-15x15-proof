import LowerAudit.ReverseReq
import LowerAudit.ReverseRecords
import Lower19.Check19
import Lower19.DiagOpen

/-! 离线诊断。逐层导出论文约定的排序前文本。外部比对器不参与定理。 -/
open LB LB.EV

private def encode (s : PS) : String :=
  String.intercalate ";" (s.map fun p => s!"{p.1},{p.2}")

private def compareRows (dir : System.FilePath) (reference : List String)
    (key : String) (write : IO.FS.Handle → IO Unit) : IO Unit := do
  IO.FS.withFile (dir / (key ++ ".txt")) .writeNew write
  let args := #["-B", "LowerAudit/compare.py", dir.toString, key] ++ reference.toArray
  let output ← IO.Process.output {cmd := "python", args}
  if output.exitCode != 0 then throw (IO.userError (output.stdout ++ output.stderr))
  IO.print output.stdout
  (← IO.getStdout).flush

private def rules (dir : System.FilePath) (ref : List String) (t out : ReqTable)
    (m supportCount : Nat) (terminal : Bool) : IO Unit := do
  if out.size != supportCount then
    throw (IO.userError s!"R{m}.supports expected {supportCount}, got {out.size}")
  compareRows dir ref s!"R{m}" fun file => do
    for (a,hs) in out do
      let start := encode a ++ "|"
      for h in hs do file.putStrLn (start ++ encode h)
  LB.Diag.reviewReq t out m terminal
  (← IO.getStdout).flush

private def layer (dir : System.FilePath) (ref : List String) (ix : Index)
    (j count : Nat) : IO Records := do
  let ks := candidates ix j
  if ks.size != count then throw (IO.userError s!"W{j}.tested expected {count}, got {ks.size}")
  let rs := (classify ix (5-j) ks).records
  compareRows dir ref s!"W{j}" fun file => do
    for n in rs do file.putStrLn (encode n.black)
  LB.Diag.reviewRecords ix (5-j) j rs
  (← IO.getStdout).flush
  return rs

def main (args : List String) : IO Unit := do
  let path :: ref := args | throw (IO.userError "review19 OUTPUT_DIR [REFERENCE_DIR]")
  if ref.length > 1 then throw (IO.userError "too many arguments")
  let dir : System.FilePath := path
  IO.FS.createDir dir
  let r7 := reduceReq terminalRaw 7
  rules dir ref terminalRaw r7 7 1588 true
  let r6 := stepReq r7 6
  rules dir ref r7 r6 6 28666 false
  let r5 := stepReq r6 5
  rules dir ref r6 r5 5 107149 false
  let rs5 ← layer dir ref (leafIndex r5) 5 129774
  let rs4 ← layer dir ref (parentIndex rs5) 4 22514
  let rs3 ← layer dir ref (parentIndex rs4) 3 1678
  let _ ← layer dir ref (parentIndex rs3) 2 34
  compareRows dir ref "opening" fun file => do
    for w in diagWhites do file.putStrLn (encode [w])
  IO.println "PASS"
