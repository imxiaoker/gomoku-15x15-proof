import LowerCore.EvalProofCache
import LowerCore.EvalProofLeaf

/-! 对一级活跃测试扫描的三个契约。每次子查询都保持同一个缓存不变量。 -/
namespace LB.EV

abbrev Links := List (Link Node)

def code (d : PS) (e : Link Node) : Nat := mask (bits d) (domain e)

def encoded (d : PS) (es : Links) : Rows := es.map (fun e => (code d e, e))

def AllOK (c : Goal) (es : Links) (w : PS) : Prop :=
  ∀ e ∈ es, Passed c e w

def RowsOK (g : Meanings) (c : Goal) (run : Runner) (x : PS) (es : Links) : Prop :=
  ∀ w, Sep x w → ∀ e ∈ es, ∀ cache, Reliable g cache →
    Answer g false (Passed c e w) (fails run e w cache)

def WhiteCandidate (c : Goal) (es : Links) (d : PS) (m : Nat) (w : PS) (p : Pt) : Prop :=
  m &&& (bits d).getD p 0 ≠ 0 ∧ p ∉ w ∧ AllOK c es (p :: w)

variable {x w : PS} {g : Meanings} {c : Goal} {es : Links} {run : Runner}

theorem RowsOK.tail {e : Link Node} (ok : RowsOK g c run x (e :: es)) :
    RowsOK g c run x es :=
  fun w hw l hl => ok w hw l (List.mem_cons_of_mem e hl)

theorem passed_correct (d : PS) (ok : RowsOK g c run x es) (hw : Sep x w)
    (cache : Cache) (hc : Reliable g cache) :
    Answer g true (AllOK c es w) (passed run w (encoded d es) cache) := by
  induction es generalizing cache with
  | nil => exact ⟨⟨fun _ _ he => by contradiction, fun _ => rfl⟩, hc⟩
  | cons e es ih =>
    have first := ok w hw e List.mem_cons_self cache hc
    simp only [encoded, List.map_cons, passed]
    generalize hh : fails run e w cache = r at first ⊢
    obtain ⟨b, k⟩ := r
    obtain ⟨hb, hk⟩ := first
    change b = false ↔ Passed c e w at hb
    have all : AllOK c (e :: es) w ↔ Passed c e w ∧ AllOK c es w := by simp [AllOK]
    cases b with
    | false =>
      have h := ih ok.tail k hk
      rw [all, and_iff_right (hb.mp rfl)]
      exact h
    | true =>
      refine ⟨?_, hk⟩
      change false = true ↔ _
      simp [all, ← hb]

theorem common_correct (d : PS) (ok : RowsOK g c run x es) (hw : Sep x w)
    (acc : Option Nat) (cache : Cache) (hc : Reliable g cache) :
    let r := common run w (encoded d es) acc cache
    Scan (fun e => Passed c e w) (code d) es acc r.1 ∧ Reliable g r.2 := by
  induction es generalizing acc cache with
  | nil => exact ⟨Scan.nil, hc⟩
  | cons e es ih =>
    have first := ok w hw e List.mem_cons_self cache hc
    simp only [encoded, List.map_cons, common]
    generalize hh : fails run e w cache = r at first ⊢
    obtain ⟨b, k⟩ := r
    obtain ⟨hb, hk⟩ := first
    change b = false ↔ Passed c e w at hb
    cases b with
    | false =>
      have h := ih ok.tail acc k hk
      exact ⟨Scan.keep (hb.mp rfl) h.1, h.2⟩
    | true =>
      have hbad : ¬ Passed c e w := fun he => Bool.false_ne_true (hb.mpr he).symm
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hzero : meet acc (code d e) = 0
      · simp only [hzero, BEq.rfl, ↓reduceIte]
        refine ⟨Scan.cut hbad ?_, hk⟩
        rw [hzero]
        exact Scan.zero
      · have h := ih ok.tail (some (meet acc (code d e))) k hk
        simp only [beq_iff_eq, hzero, ↓reduceIte]
        exact ⟨Scan.cut hbad h.1, h.2⟩

theorem unresolved_correct (d : PS) (m : Nat) (ok : RowsOK g c run x es) (hw : Sep x w)
    (ps : PS) (hx : ∀ p ∈ ps, p ∉ x) (cache : Cache) (hc : Reliable g cache) :
    Answer g false (∃ p ∈ ps, WhiteCandidate c es d m w p)
      (unresolved run (encoded d es) (bits d) m w ps cache) := by
  induction ps generalizing cache with
  | nil =>
    refine ⟨?_, hc⟩
    simp [unresolved]
  | cons p ps ih =>
    have hp := hx p List.mem_cons_self
    have ht : ∀ q ∈ ps, q ∉ x := fun q hq => hx q (List.mem_cons_of_mem p hq)
    have alternatives : (∃ q ∈ p :: ps, WhiteCandidate c es d m w q) ↔
        WhiteCandidate c es d m w p ∨ ∃ q ∈ ps, WhiteCandidate c es d m w q := by simp
    rw [unresolved, alternatives]
    split
    · rename_i h
      have no : ¬ WhiteCandidate c es d m w p := by
        intro cand
        rcases (Bool.or_eq_true _ _).mp h with h | h
        · exact cand.1 (beq_iff_eq.mp h)
        · exact cand.2.1 (List.contains_iff_mem.mp h)
      rw [or_iff_right no]
      exact ih ht cache hc
    · rename_i h
      have hm : m &&& (bits d).getD p 0 ≠ 0 :=
        fun he => h ((Bool.or_eq_true _ _).mpr (.inl (beq_iff_eq.mpr he)))
      have hw' : p ∉ w :=
        fun he => h ((Bool.or_eq_true _ _).mpr (.inr (List.contains_iff_mem.mpr he)))
      have hs : Sep x (p :: w) := by
        intro q hq hh
        rcases List.mem_cons.mp hh with rfl | hh
        · exact hp hq
        · exact hw hq hh
      have first := passed_correct d ok hs cache hc
      generalize hh : passed run (p :: w) (encoded d es) cache = r at first ⊢
      obtain ⟨b, k⟩ := r
      obtain ⟨hb, hk⟩ := first
      change b = true ↔ AllOK c es (p :: w) at hb
      cases b with
      | true =>
        exact ⟨⟨fun _ => .inl ⟨hm, hw', hb.mp rfl⟩, fun _ => rfl⟩, hk⟩
      | false =>
        have no : ¬ WhiteCandidate c es d m w p := fun cand => Bool.false_ne_true (hb.mpr cand.2.2)
        rw [or_iff_right no]
        exact ih ht k hk

end LB.EV
