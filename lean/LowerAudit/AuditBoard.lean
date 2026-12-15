import LowerAudit.Audit19
import Lower19.BoardResult
import Lower19.Square15

/-! M7 复用原计算命题的表达式检查，另核对子盘结论及新增模块的全部声明。 -/
namespace LowerAudit
open Lean Elab Command Lower19

private def mbTarget : Prop := ∀ B, ¬ BWMB B (empty B) 18
private def boardTarget : Prop := ∀ B, ¬ BWB B (empty B) 18
private def planeTarget : Prop := ¬ BWB (fun _ => True) (empty (fun _ => True)) 18

set_option maxHeartbeats 0 in
run_cmd do
  let a ← checkLower
  for (n, target) in [(``lower19_mb, ``mbTarget), (``lower19_board, ``boardTarget),
      (``lower19_plane, ``planeTarget)] do
    let .thmInfo t ← inModule n `Lower19.BoardResult | throwError m!"missing theorem {n}"
    let .defnInfo expected ← getConstInfo target | throwError m!"missing target {target}"
    -- 平面谓词的匿名绑定名随模块而变。只按 α 等价比对陈述，不展开规则。
    unless t.type == expected.value do throwError m!"wrong statement of {n}"
    exactDeps n (base ++ [a])
  let modules := [`Lower19.BoardSpec, `Lower19.BoardTransfer, `Lower19.Square15, `Lower19.BoardResult]
  let env ← getEnv
  for m in modules do
    let mut count : Nat := 0
    for (n, ci) in env.constants do
      let some i := env.getModuleIdxFor? n | continue
      unless env.header.moduleNames[i.toNat]! == m do continue
      if let .axiomInfo _ := ci then throwError m!"new assumption {n}"
      if ci.isUnsafe then throwError m!"unexpected implementation {n}"
      for dep in ← collectAxioms n do
        unless base.contains dep || (m == `Lower19.BoardResult && dep == a) do
          throwError m!"unexpected dependency {dep} in {n}"
      count := count + 1
    if count == 0 then throwError m!"empty module {m}"
    logInfo m!"{m}: checked {count} declarations"

end LowerAudit

#print axioms lower19_mb
#print axioms lower19_board
#print axioms lower19_plane
#print axioms Lower19.BWB.toMB
#print axioms Lower19.full_draw
#print axioms Lower19.transfer_mb
#print axioms Lower19.Square15.Represents.bw_iff
#print axioms Lower19.Square15.toPosition_iff
#print axioms Lower19.Square15.fromPosition_iff
#print axioms Lower19.Square15.empty_iff
