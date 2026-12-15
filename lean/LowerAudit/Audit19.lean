import Lower19.Result19
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! 独立检查下界目标、七个见证、计算命题和依赖。审计不执行下界检查器。 -/
namespace LowerAudit
open Lean Elab Command

def base : List Name := [``propext, ``Classical.choice, ``Quot.sound]

-- 由规则与表 3 第一列独立给出，不从待验定义、证明或计算结果提取。
private def intendedLower : Prop := ¬ Gomoku.BW Gomoku.empty 18
private def intendedAll : Prop := ∀ d : Nat, d ≤ 18 → ¬ Gomoku.BW Gomoku.empty d
private def intendedJoint : Prop := Lower19.Lower19All ∧ Gomoku.BW Gomoku.empty 33
private def intendedUpper : Prop := Gomoku.BW Gomoku.empty 33
private def witnesses : List (LB.Pt × LB.Pt) := [
  ((-1,-1), (-2,-2)), ((0,-1), (0,-2)), ((-1,0), (-2,0)), ((1,0), (2,0)),
  ((-1,1), (0,1)), ((0,1), (0,2)), ((1,1), (2,2))]

def inModule (n m : Name) : CommandElabM ConstantInfo := do
  let env ← getEnv
  let some i := env.getModuleIdxFor? n | throwError m!"missing import for {n}"
  unless env.header.moduleNames[i.toNat]! == m do
    throwError m!"wrong module for {n}, expected {m}"
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty && !ci.isUnsafe do throwError m!"invalid declaration {n}"
  return ci

private def definition (n m : Name) : CommandElabM DefinitionVal := do
  let .defnInfo d ← inModule n m | throwError m!"expected a definition for {n}"
  unless d.safety == .safe do throwError m!"invalid definition {n}"
  return d

private def compareDef (n m literal : Name) : CommandElabM Unit := do
  let actual ← definition n m
  let .defnInfo expected ← getConstInfo literal | throwError m!"missing reference {literal}"
  unless actual.type.equal expected.type && actual.value.equal expected.value do
    throwError m!"definition mismatch for {n}"

def exactDeps (n : Name) (expected : List Name) : CommandElabM Unit := do
  let actual ← collectAxioms n
  unless expected.eraseDups.length == expected.length && actual.size == expected.length &&
      expected.all actual.contains do
    throwError m!"wrong dependencies for {n}: {actual}"

def conclusion (n m target : Name) (expected : List Name) : CommandElabM TheoremVal := do
  let .thmInfo th ← inModule n m | throwError m!"expected a theorem for {n}"
  unless th.type.equal (mkConst target) do throwError m!"wrong statement of {n}"
  exactDeps n expected
  return th

private def eqTrue (b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``Bool.true)

private def checkComputation : CommandElabM Name := do
  let m := `Lower19.Result19
  let h := `Lower19.checked
  let a := (h ++ `_native).str ("native" ++ "_decide") ++ `ax_1
  let .axiomInfo dep ← inModule a m | throwError m!"expected computation declaration {a}"
  let .thmInfo checked ← inModule h m | throwError m!"expected theorem {h}"
  let table := mkConst ``LB.table3
  let wrapper ← definition `Lower19.verified19 `Lower19.Sound19
  let target := eqTrue (mkApp (mkConst ``Lower19.verified19) table)
  unless checked.type.equal target do throwError m!"wrong theorem type for {h}"
  -- 以标准 Bool 等式的判定实例独立构造闭项，检查封装定义和计算公理两处。
  let b := mkApp (mkConst ``LB.check19) table
  let prop := eqTrue b
  let inst := mkApp2 (mkConst ``instDecidableEqBool) b (mkConst ``Bool.true)
  let decided := mkApp2 (mkConst ``Decidable.decide) prop inst
  unless (mkApp wrapper.value table).headBeta.equal decided do
    throwError "unexpected definition of verified19"
  unless dep.type.equal (eqTrue decided) do throwError m!"wrong computation type for {a}"
  let truth := mkApp3 (mkConst ``of_decide_eq_true) prop inst (mkConst a)
  let shown := Expr.letE `this prop truth (.bvar 0) true
  unless checked.value.equal (mkApp3 (mkConst ``decide_eq_true) prop inst shown) do
    throwError m!"wrong conversion proof for {h}"
  let additional := (← collectAxioms h).filter fun n => !base.contains n
  unless additional == #[a] do throwError m!"wrong computation dependencies for {h}"
  let full ← liftTermElabM <| withOptions (fun o => pp.all.set o true) (Meta.ppExpr dep.type)
  logInfo m!"{h} : {target}\n{a} : {full}"
  return a

def checkLower : CommandElabM Name := do
  unless Lean.versionString == "4.36.0" do throwError "unexpected Lean version"
  compareDef `Lower19.Lower19 `Lower19.Lower19Spec ``intendedLower
  compareDef `Lower19.Lower19All `Lower19.Lower19Spec ``intendedAll
  compareDef `Lower19.Bounds19_33 `Lower19.Lower19Spec ``intendedJoint
  compareDef `Gomoku.Upper33 `Gomoku.Spec ``intendedUpper
  compareDef `LB.table3 `Lower19.Table3 ``witnesses
  let _ ← definition `LB.check19 `Lower19.Check19
  let a ← checkComputation
  let .thmInfo sound ← inModule `Lower19.sound19 `Lower19.Sound19
    | throwError "expected soundness theorem"
  let .forallE _ ty (.forallE _ hyp result .default) .implicit := sound.type
    | throwError "unexpected quantifiers in sound19"
  unless ty.equal (← getConstInfo ``witnesses).type &&
      hyp.equal (eqTrue (mkApp (mkConst ``Lower19.verified19) (.bvar 0))) &&
      result.equal (mkConst ``Lower19.Lower19) do throwError "wrong type of sound19"
  unless (← collectAxioms sound.name).all base.contains do
    throwError "sound19 depends on a nonstandard assumption"
  let lower ← conclusion `lower19 `Lower19.Result19 `Lower19.Lower19 (base ++ [a])
  let all ← conclusion `lower19_all `Lower19.Result19 `Lower19.Lower19All (base ++ [a])
  unless lower.value.equal
      (mkApp2 (mkConst sound.name) (mkConst ``LB.table3) (mkConst ``Lower19.checked)) do
    throwError "lower19 must apply sound19 directly to the checked table"
  unless [`lower19, `Gomoku.BW.mono].all all.value.getUsedConstants.contains do
    throwError "lower19_all must use lower19 and BW.mono"
  return a

-- 编译器生成的构造子编号实现有一个固定的读取标签表达式。单独核对其形状。
private def tagBody (ind : Name) : Expr → Bool
  | .lam _ ty body _ =>
    if body.isLambda then tagBody ind body
    else ty.getAppFn.isConstOf ind && body.equal
      (mkApp2 (mkConst ``getObjTagNat [1]) (ty.liftLooseBVars 0 1) (mkBVar 0))
  | _ => false

private def checkTag (ci : ConstantInfo) : CommandElabM Unit := do
  let n := ci.name
  let .defnInfo d := ci | throwError m!"unexpected implementation {n}"
  let .str (.str ind "ctorIdx") "_impl" := n | throwError m!"unexpected implementation {n}"
  let .inductInfo _ ← getConstInfo ind | throwError m!"no inductive type for {n}"
  let parent ← getConstInfo n.getPrefix
  unless !parent.isUnsafe && d.type.equal parent.type && tagBody ind d.value do
    throwError m!"unexpected tag reader {n}"

/-- 对导入的项目模块检查声明清单，包含私有声明与自动生成的定理。 -/
def inventory (lower : Name) (upper : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let allowed := lower :: upper
  let mut found : List Name := []
  let mut thms : Nat := 0
  let mut tags : Nat := 0
  for (n, ci) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if [`Init, `Std, `Lean, `Lake].any (·.isPrefixOf m) then continue
    if ci.isUnsafe then
      checkTag ci
      tags := tags + 1
      continue
    if let .axiomInfo _ := ci then
      unless allowed.contains n do throwError m!"unexpected declaration {n} in {m}"
      found := n :: found
    if ci.isTheorem then thms := thms + 1
    for dep in ← collectAxioms n do
      if base.contains dep then continue
      if dep == lower && (m == `Lower19.Result19 || m == `Bounds19.Joint) then continue
      if upper.contains dep && (m == `Upper || m == `Bounds19.Joint || m.isPrefixOf dep) then
        continue
      throwError m!"unexpected dependency {dep} in {m}, declaration {n}"
  unless allowed.length == found.length && allowed.all found.contains do
    throwError m!"wrong project dependency inventory: {found}"
  logInfo m!"Project theorems: {thms}. Constructor tags: {tags}. Computation results: {found.length}."

end LowerAudit

set_option maxHeartbeats 0 in
run_cmd do
  let lower ← LowerAudit.checkLower
  LowerAudit.inventory lower []
  Lean.logInfo "lower19 and lower19_all verified with one computation result."

#print axioms Lower19.sound19
#print axioms lower19
#print axioms lower19_all
