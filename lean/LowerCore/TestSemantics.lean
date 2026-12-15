import LowerCore.Game
import LowerCore.EvalExec

namespace LB
open EV

abbrev Goal := PS → PS → Prop

/-- 依赖域之外的白点不改变测试。 -/
def MonOn (d : PS) (p : PS → Prop) : Prop :=
  ∀ w v, (∀ z ∈ d, z ∈ w → z ∈ v) → p w → p v

def Passed (c : Goal) (e : Link Node) (w : PS) : Prop :=
  e.gap ∈ w ∨ c e.child.black (untr w e.offset)

def Post (ix : Index) (c : Goal) (x w : PS) : Prop :=
  match ix with
  | .top t => ∀ h ∈ active t (fun z h => tr h z) x, Hits h w
  | .prev t => ∀ e ∈ active t shiftLink x, Passed c e w

/-- F = 0。把定义延拓到可能重叠的查询参数，黑点一律不可作白点。
    在真实局面及每条合法后继上 diff w x = w。 -/
def Can (ix : Index) (c : Goal) (x w : PS) : Prop :=
  ∃ y, Reply x (diff w x) y ∧ Post ix c x (y ++ diff w x)

def emptyGoal : Goal := fun _ _ => True

inductive Model : Nat → Index → Goal → Prop
  | top (r : ReqTable) : Model 0 (leafIndex r) emptyGoal
  | next {d : Nat} {ix : Index} {c : Goal} (rs : Records)
      (prev : Model d ix c)
      (exactNodes : ∀ n ∈ rs, makeNode ix n.black = n) :
        Model (d+1) (parentIndex rs) (Can ix c)

end LB
