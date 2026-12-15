import LowerCore.Strategy
import LowerCore.DeriveProof

namespace LB

/-- 白 j 后满足 t 时，既未形成黑五，也能再守 n 次黑着。 -/
def Defense (five : PS → Prop) (t : ReqTable) (j n : Nat) : Prop :=
  ∀ x w, x.Nodup → x.length = j → Sep x w → Holds t x w →
    ¬ five x ∧ Safe free five n x w

variable {five : PS → Prop} {t : ReqTable} {j n d : Nat} {x w : PS}

theorem Defense.step (h : Defense five t (j+1) n) (good : Good t (j+1))
    (early : ∀ (x w : PS), x.length ≤ j → Sep x w → Holds t x w → ¬ five x) :
    Defense five (stepReq t j) j (n+1) := by
  intro x w nd len sep holds
  refine ⟨early x w (Nat.le_of_eq len) sep (inherit_sound good (Nat.le_of_eq len) sep holds),?_⟩
  intro p _ hx hw
  obtain ⟨y,hy,hit⟩ := step_sound good nd len sep holds hx hw
  have sr := reply_sep (sep_cons sep hw) hy
  obtain ⟨no,safe⟩ := h _ _ (List.nodup_cons.mpr ⟨hx,nd⟩) (by simp [len]) sr hit
  exact ⟨no,y,hy,safe⟩

theorem S.safe (endgame : Defense five t j n)
    (short : ∀ a : PS, a.length < j → ¬ five a)
    (len : x.length + d = j) (nd : x.Nodup) (sep : Sep x w) (s : S t d x w) :
    ¬ five x ∧ ∃ y, Reply x w y ∧ Safe free five (n+d) x (y ++ w) := by
  induction d generalizing x w with
  | zero =>
    obtain ⟨y,hy,hh⟩ := s
    obtain ⟨no,safe⟩ := endgame _ _ nd len (reply_sep sep hy) hh
    exact ⟨no,y,hy,safe⟩
  | succ d ih =>
    obtain ⟨y,hy,next⟩ := s
    refine ⟨short _ (by omega),y,hy,?_⟩
    intro p _ px pw
    exact ih (by rw [List.length_cons]; omega) (List.nodup_cons.mpr ⟨px,nd⟩)
      (sep_cons (reply_sep sep hy) pw) (next _ px pw)

end LB
