import Bench.Small
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- 单独运行本文件也先验证审定稿。校验过程不作为任何定理的前提。
run_cmd do
  let cmd := if System.Platform.isWindows then "python" else "python3"
  let r ← IO.Process.output { cmd, args := #["tools/check_spec.py"] }
  unless r.exitCode == 0 do throwError m!"{r.stderr}"
  Lean.logInfo r.stdout.trimAscii.toString

-- 试点目标的运行测试不允许带入额外计算依赖。
open Lean
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Quot.sound, ``Classical.choice]
  let mut total : Nat := 0
  for (n, ci) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless (`Pilot).isPrefixOf mod || (`Bench).isPrefixOf mod do continue
    if let .axiomInfo _ := ci then throwError m!"unapproved declaration {n}"
    unless ci.isTheorem do continue
    for dep in ← collectAxioms n do
      unless allowed.contains dep do throwError m!"unexpected dependency {dep} in {n}"
    total := total + 1
  logInfo m!"Pilot and Bench modules: {total} theorem declarations checked. No extra dependencies."
