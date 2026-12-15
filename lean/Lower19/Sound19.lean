import Lower19.Lower19Spec
import Lower19.Opening
import Lower19.TerminalProof
import LowerCore.Candidates
import LowerCore.Suffix
import LowerCore.Transfer

/-! 只要可执行检查通过，就存在九次黑着均不成五的白方策略。
此处不假定七个见证的值。 -/
namespace LB
open EV

private theorem levels_sound {t : ReqTable} {ix : Index} {d j : Nat} {c : Goal}
    {rows : List (Pt × Pt)} (model : Model d ix c) (chain : Chain t d j ix c)
    (total : d + j = 5) (ok : runLevels ix d j rows = true) (a : Pt) :
    ∃ y, Reply [a] [] y ∧ ∀ b, b ∉ [a] → b ∉ y → S t 3 [b,a] y := by
  rw [runLevels] at ok
  obtain ⟨idx,ok⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨recOk,ok⟩ := Bool.and_eq_true_iff.mp ok
  have complete := classify_complete model (tested_of_index idx)
  have shape := shaped_of_ok recOk
  match j with
  | 0 | 1 => exact False.elim (Bool.false_ne_true ok)
  | 2 =>
    have hd : d = 3 := by omega
    subst d
    obtain ⟨ends,seven⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨y,hy,answer⟩ := opening model complete ends seven a
    refine ⟨y,hy,fun b hx hw => can_implies_S chain (by simp)
      (sep_cons ?_ hw) (answer b hx hw)⟩
    simpa using reply_sep (x := [a]) (w := []) (by simp [Sep]) hy
  | k+3 =>
    exact levels_sound (.next _ model (classify_exact model)) (.step chain complete shape)
      (by omega) ok a
termination_by j

private theorem end19 (g : Good terminalRaw 7) (g7 : Good (reduceReq terminalRaw 7) 7)
    (g6 : Good (stepReq (reduceReq terminalRaw 7) 6) 6) :
    Defense PlaneFive (stepReq (stepReq (reduceReq terminalRaw 7) 6) 5) 5 4 := by
  have early7 : ∀ x w, Sep x w → Holds (reduceReq terminalRaw 7) x w → ¬ PlaneFive x :=
    fun _ _ sep h => terminal_no_five sep (reduce_sound g sep h)
  have d7 : Defense PlaneFive (reduceReq terminalRaw 7) 7 2 := by
    intro x w _ _ sep h
    exact ⟨early7 x w sep h,terminal_safe sep (reduce_sound g sep h)⟩
  have d6 := d7.step g7 (fun x w _ => early7 x w)
  apply d6.step g6
  intro x w len sep h
  -- 这一步必须只对当前支撑大小以内的行取继承。
  exact early7 x w sep (inherit_sound g7 (by omega) sep h)

theorem check19_safe {rows : List (Pt × Pt)} (ok : check19 rows = true) :
    Safe free PlaneFive 9 [] [] := by
  simp only [check19,Bool.and_eq_true] at ok
  obtain ⟨raw,r7,r6,r5,levels⟩ := ok
  have endgame := end19 (validFamily_sound raw) (validFamily_sound r7) (validFamily_sound r6)
  have short : ∀ x : PS, x.length < 5 → ¬ PlaneFive x :=
    fun _ len h => Nat.not_le.mpr len (five_length h)
  intro a _ _ _
  obtain ⟨y,hy,next⟩ := levels_sound (.top _) (.top _ (validFamily_sound r5)) rfl levels a
  refine ⟨short [a] (by simp),y,hy,?_⟩
  rw [List.append_nil]
  intro b _ hx hw
  have sep : Sep [a] y := by simpa using reply_sep (x := [a]) (w := []) (by simp [Sep]) hy
  exact S.safe endgame short rfl (List.nodup_cons.mpr ⟨hx,by simp⟩)
    (sep_cons sep hw) (next b hx hw)

end LB

namespace Lower19

def verified19 (rows : List (LB.Pt × LB.Pt)) : Bool :=
  decide (LB.check19 rows = true)

theorem sound19 {rows : List (LB.Pt × LB.Pt)} (h : verified19 rows = true) : Lower19 :=
  LB.transfer_empty 9 (LB.check19_safe (of_decide_eq_true h))

end Lower19
