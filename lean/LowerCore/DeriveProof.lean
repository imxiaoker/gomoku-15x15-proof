import LowerCore.DeriveProofEmit
import LowerCore.GlueProof

/-! 将并集枚举的完备性与各并的标记递归合成，得到 §6.2 倒推的可执行版本。 -/
namespace LB
open Back ReqBuild

variable {t : ReqTable} {m : Nat} {x w : PS} {p : Pt}

theorem step_cover (good : Good t (m+1)) : CoversStep (stepReq t m) t m := by
  refine ⟨fun _ _ row len => inherit_cover row len, ?_⟩
  intro rs ne src bound
  apply derived_cover good ne src bound
  exact glued_true (carrier_sorted rs) (carrier_nonempty good ne src)
    (carrier_length bound) (carrier_blocks good src)

theorem inherit_sound (good : Good t (m+1)) (len : x.length ≤ m) (sep : Sep x w)
    (h : Holds (stepReq t m) x w) : Holds t x w :=
  inherit good (step_cover good) len sep h

theorem step_sound (good : Good t (m+1)) (_nd : x.Nodup) (len : x.length = m)
    (sep : Sep x w) (hh : Holds (stepReq t m) x w) (_hp : p ∉ x) (hpw : p ∉ w) :
    ∃ y, Reply (p :: x) w y ∧ Holds t (p :: x) (y ++ w) :=
  lb_step good (step_cover good) (Nat.le_of_eq len) sep hh hpw

end LB
