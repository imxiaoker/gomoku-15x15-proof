import LowerAudit.Audit19
import Bounds19.Joint
import ClassAudit

/-! 在合并定理的导入环境重做上下界检查。 -/
namespace LowerAudit
open Lean Elab Command

-- 使用锁定版 ClassAudit 中的原有比较函数，保留其私有声明和模块边界。
macro "checkUpperClass%" : term =>
  pure (mkIdent (mkPrivateNameCore `ClassAudit `ClassAudit.checkClassProof))
macro "checkUpperRoot%" : term =>
  pure (mkIdent (mkPrivateNameCore `ClassAudit `ClassAudit.checkConclusion))

def checkJoint : CommandElabM Unit := do
  let lower ← checkLower
  let reps := Gomoku.reps
  unless reps.length == 35 && reps.eraseDups.length == 35 do
    throwError "expected 35 distinct representatives"
  let upper ← reps.mapM checkUpperClass%
  unless upper.eraseDups.length == 35 && !upper.contains lower do
    throwError "computation names must be distinct"
  checkUpperRoot% upper
  let _ ← conclusion `upper33 `Upper `Gomoku.Upper33 (base ++ upper)
  let joint ← conclusion `bounds19_33 `Bounds19.Joint `Lower19.Bounds19_33 (base ++ lower :: upper)
  unless [`lower19_all, `upper33].all joint.value.getUsedConstants.contains do
    throwError "bounds19_33 must use lower19_all and upper33"
  inventory lower upper
  logInfo "bounds19_33 verified with 1 lower and 35 upper computation results."

end LowerAudit

set_option maxHeartbeats 0 in
run_cmd LowerAudit.checkJoint

#print axioms lower19
#print axioms lower19_all
#print axioms upper33
#print axioms bounds19_33
