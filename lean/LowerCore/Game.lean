import LowerCore.Basic

namespace LB

def Sep (x w : PS) : Prop := ∀ ⦃p⦄, p ∈ x → p ∉ w

def Reply (x w y : PS) : Prop :=
  y = [] ∨ ∃ p, p ∉ x ∧ p ∉ w ∧ y = [p]

def Row (t : ReqTable) (a h : PS) : Prop := h ∈ t.getD a []

def Hits (a w : PS) : Prop := ∃ p ∈ a, p ∈ w

def Holds (t : ReqTable) (x w : PS) : Prop :=
  ∀ a h z, Row t a h → tr a z ⊆ x → Hits (tr h z) w

def Good (t : ReqTable) (m : Nat) : Prop :=
  ∀ a h, Row t a h →
    2 ≤ a.length ∧ a.length ≤ m ∧ sortPts a = a ∧ anchor a = O ∧ Sep a h ∧ h.Nodup

/-- 黑方着点可受限，辅助白方可用虚手。 -/
def Safe (allow : PS → Pt → Prop) (five : PS → Prop) : Nat → PS → PS → Prop
  | 0, _, _ => True
  | n+1, x, w =>
    ∀ p, allow x p → p ∉ x → p ∉ w →
      ¬ five (p :: x) ∧
      ∃ y, Reply (p :: x) w y ∧ Safe allow five n (p :: x) (y ++ w)

def free : PS → Pt → Prop := fun _ _ => True

end LB
