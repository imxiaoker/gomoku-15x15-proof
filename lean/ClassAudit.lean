import Gomoku
import Bench.Embed
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! 审计工具独立于证明。所有表达式比较用 Expr.equal，绝不归约证书或执行核对器。 -/
namespace ClassAudit
open Lean Elab Command Gomoku Gomoku.GKPC

private def base : List Name := [``propext, ``Quot.sound, ``Classical.choice]

private def classModule (p : Cell) : Name :=
  .str `Classes s!"{Char.ofNat (65 + p.2.val)}{15 - p.1.val}"

-- 重新精化坐标对字面量，不从待检公理提取代表元或判定实例。
private def literal (p : Cell) : CommandElabM Expr := liftTermElabM do
  let row := Syntax.mkNumLit (toString p.1.val)
  let col := Syntax.mkNumLit (toString p.2.val)
  let e ← Term.elabTerm (← `(term| ($row, $col))) (some (mkConst ``Gomoku.Cell))
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

private def eqTrue (b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``Bool.true)

private def inModule (n m : Name) : CommandElabM ConstantInfo := do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? n | throwError m!"missing imported declaration {n}"
  unless env.header.moduleNames[idx.toNat]! == m do
    throwError m!"wrong module for {n}, expected {m}"
  let info ← getConstInfo n
  unless info.levelParams.isEmpty && !info.isUnsafe do throwError m!"invalid declaration {n}"
  return info

private def singleDep (n a : Name) : CommandElabM Unit := do
  let extras := (← collectAxioms n).filter fun dep => !base.contains dep
  unless extras == #[a] do throwError m!"unexpected dependencies for {n}: {extras}"

private def checkClassProof (p : Cell) : CommandElabM Name := do
  let m := classModule p
  let b := m ++ `cert
  let h := m ++ `checked
  let root := m ++ `bound
  let a := (h ++ `_native).str ("native" ++ "_decide") ++ `ax_1
  let .defnInfo data ← inModule b m | throwError m!"not a definition: {b}"
  unless data.safety == .safe && data.type.equal (mkConst ``ByteArray) do
    throwError m!"wrong certificate type or safety: {b}"
  let .app (.const ``Bench.unpack []) (.lit (.strVal packed)) := data.value
    | throwError m!"expected unpack of one string literal: {b}"
  if packed.isEmpty then throwError m!"empty embedded certificate: {b}"

  let w ← literal p
  let cert := mkConst b
  let target := eqTrue (mkApp2 (mkConst ``verifiedCheck) w cert)
  let .thmInfo checked ← inModule h m | throwError m!"missing theorem {h}"
  unless checked.type.equal target do throwError m!"wrong theorem type: {h}"
  let .thmInfo bound ← inModule root m | throwError m!"missing theorem {root}"
  unless bound.value.equal (mkApp3 (mkConst ``verifiedClass_bound) w cert (mkConst h)) do
    throwError m!"expected direct application of verifiedClass_bound: {root}"
  singleDep h a
  singleDep root a

  -- 两次独立比对。只展开 verifiedCheck 一层，另显式构造标准 Bool 判定实例。
  let .defnInfo defn ← getConstInfo ``verifiedCheck | throwError "missing verifiedCheck"
  let lhs := (mkApp2 defn.value w cert).headBeta
  let check := mkApp2 (mkConst ``checkClass) w cert
  let inst := mkApp2 (mkConst ``instDecidableEqBool) check (mkConst ``Bool.true)
  unless lhs.equal (mkApp2 (mkConst ``Decidable.decide) (eqTrue check) inst) do
    throwError "unexpected definition of verifiedCheck"
  -- 原生计算给出布尔真值。show 产生一个局部 this，前后转换同用上面的判定实例。
  let prop := eqTrue check
  let truth := mkApp3 (mkConst ``of_decide_eq_true) prop inst (mkConst a)
  let shown := Expr.letE `this prop truth (.bvar 0) true
  unless checked.value.equal (mkApp3 (mkConst ``decide_eq_true) prop inst shown) do
    throwError m!"wrong proof term: {h}"
  let .axiomInfo dep ← inModule a m | throwError m!"wrong declaration kind: {a}"
  unless dep.type.equal (eqTrue lhs) do throwError m!"wrong computation type: {a}"
  let full ← liftTermElabM <| withOptions (fun o => pp.all.set o true) (Meta.ppExpr dep.type)
  logInfo m!"{h} : {target}\n{a} : {full}"
  return a

private def checkConclusion (nativeDeps : List Name) : CommandElabM Unit := do
  let .thmInfo u ← inModule `upper33 `Upper | throwError "missing theorem upper33"
  unless u.type.equal (mkConst ``Gomoku.Upper33) do throwError "wrong type of upper33"
  let required := ``upper33_of_classes :: reps.map (fun p => classModule p ++ `bound)
  let used := u.value.getUsedConstants
  for n in required do
    unless used.contains n do throwError m!"upper33 is missing {n}"
  let allDeps ← collectAxioms `upper33
  unless allDeps.size == 38 && (base ++ nativeDeps).all allDeps.contains do
    throwError m!"unexpected dependencies of upper33: {allDeps}"

-- 枚举导入的项目模块，私有和自动生成的定理也逐项检查。
private def checkAll (deps : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut total : Nat := 0
  let mut math : Nat := 0
  let mut ax : Nat := 0
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if [`Init, `Std, `Lean, `Lake].any (·.isPrefixOf m) then continue
    if let .axiomInfo _ := ci then
      unless deps.contains n do throwError m!"unexpected declaration {n} in {m}"
      ax := ax + 1
    unless ci.isTheorem do continue
    for dep in ← collectAxioms n do
      if base.contains dep then continue
      unless deps.contains dep && (m == `Upper || m.isPrefixOf dep) do
        throwError m!"unexpected dependency {dep} in {m}, theorem {n}"
    total := total + 1
    if (`Gomoku).isPrefixOf m then math := math + 1
  unless ax == deps.length && math > 0 do throwError "project inventory mismatch"
  logInfo m!"Project theorems checked: {total} ({math} in Gomoku). Computation dependencies: {ax}."

def run (one : Option Cell := none) : CommandElabM Unit := do
  let cmd := if System.Platform.isWindows then "python" else "python3"
  let r ← IO.Process.output { cmd, args := #["tools/check_spec.py"] }
  unless r.exitCode == 0 do throwError m!"{r.stderr}"
  logInfo r.stdout.trimAscii.toString
  unless Lean.versionString == "4.36.0" do throwError "expected Lean 4.36.0"
  unless reps.length == 35 && reps.eraseDups.length == 35 do throwError "invalid representatives"
  let selected := match one with | some p => [p] | none => reps
  unless selected.all reps.contains do throwError "requested cell is not a representative"
  let deps ← selected.mapM checkClassProof
  unless deps.eraseDups.length == selected.length do throwError "duplicate computation dependency"
  if one.isNone then checkConclusion deps
  checkAll deps
  if one.isNone then
    logInfo "upper33 OK. All 35 distinct literals agree with Gomoku.reps."
  else
    logInfo "Single-class audit only."

end ClassAudit
