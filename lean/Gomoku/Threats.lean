import Gomoku.Spec

namespace Gomoku
open Color
variable {X : Board} {c t : Color} {p q : Cell}

-- 规则文档定义 5。分别指定一个、两个空点，其余位置同色。
def FP (X : Board) (c : Color) (p : Cell) : Prop :=
  X p = none ∧ ∃ w : Window, (∃ i, w.cell i = p) ∧
    ∀ i, w.cell i ≠ p → X (w.cell i) = some c

def F4 (X : Board) (c : Color) (q : Cell) : Prop :=
  X q = none ∧ ∃ p, X p = none ∧ p ≠ q ∧ ∃ w : Window,
    (∃ i, w.cell i = p) ∧ (∃ i, w.cell i = q) ∧
    ∀ i, w.cell i ≠ p → w.cell i ≠ q → X (w.cell i) = some c

def HasFP (X : Board) (c : Color) : Prop := ∃ p, FP X c p

@[simp] theorem put_same : put X c p p = some c := by simp [put]

theorem put_other (h : p ≠ q) : put X c q p = X p := by simp [put, h]

theorem empty_after : put X c q p = none ↔ X p = none ∧ p ≠ q := by
  by_cases h : p = q
  · subst p; simp
  · simp [put_other h, h]

-- 引理 4。已有五连时只保留从成五点到五连的方向。
theorem FP.finish (h : FP X c p) : Five (put X c p) c := by
  obtain ⟨_, w, _, rest⟩ := h
  refine ⟨w, fun i => ?_⟩
  by_cases e : w.cell i = p
  · rw [e, put_same]
  · rw [put_other e, rest i e]

theorem five_iff_fp (ongoing : ¬ Five X c) (free : X p = none) :
    Five (put X c p) c ↔ FP X c p := by
  refine ⟨?_, FP.finish⟩
  rintro ⟨w, hw⟩
  have rest : ∀ i, w.cell i ≠ p → X (w.cell i) = some c :=
    fun i hi => (put_other hi).symm.trans (hw i)
  refine ⟨free, w, ?_, rest⟩
  by_cases h : ∃ i, w.cell i = p
  · exact h
  exact False.elim <| ongoing ⟨w, fun i => rest i (fun e => h ⟨i, e⟩)⟩

theorem no_enemy_five (diff : t ≠ c) (no : ¬ Five X c) : ¬ Five (put X t q) c := by
  rintro ⟨w, hw⟩
  apply no
  refine ⟨w, fun i => ?_⟩
  have hi := hw i
  by_cases e : w.cell i = q
  · rw [e, put_same] at hi; exact (diff (Option.some.inj hi)).elim
  · rwa [put_other e] at hi

-- 引理 5.2 的加强形式。任意颜色合法落子只要不占 p，就保留原成五点。
theorem FP.keep (h : FP X c p) (free : X q = none) (ne : p ≠ q) :
    FP (put X t q) c p := by
  obtain ⟨hp, w, mem, rest⟩ := h
  refine ⟨empty_after.mpr ⟨hp, ne⟩, w, mem, fun i hi => ?_⟩
  have e : w.cell i ≠ q := by
    intro eq
    have hc := rest i hi
    rw [eq, free] at hc
    contradiction
  rw [put_other e, rest i hi]

-- 引理 5.1。对方落子不会创造新成五点。
theorem fp_enemy (diff : t ≠ c) (free : X q = none) :
    FP (put X t q) c p ↔ FP X c p ∧ p ≠ q := by
  refine ⟨?_, fun ⟨h, ne⟩ => h.keep free ne⟩
  rintro ⟨hp, w, mem, rest⟩
  obtain ⟨h, ne⟩ := empty_after.mp hp
  refine ⟨⟨h, w, mem, fun i hi => ?_⟩, ne⟩
  have hc := rest i hi
  by_cases e : w.cell i = q
  · rw [e, put_same] at hc; exact (diff (Option.some.inj hc)).elim
  · rwa [put_other e] at hc

-- 引理 5.3。自己落在四点之外不会创造新成五点。
theorem fp_outside_four (free : X q = none) (outside : ¬ F4 X c q)
    (h : FP (put X c q) c p) : FP X c p := by
  obtain ⟨hp, w, mem, rest⟩ := h
  obtain ⟨emp, ne⟩ := empty_after.mp hp
  have old : ∀ i, w.cell i ≠ p → w.cell i ≠ q → X (w.cell i) = some c :=
    fun i hi hj => (put_other hj).symm.trans (rest i hi)
  refine ⟨emp, w, mem, fun i hi => old i hi ?_⟩
  exact fun e => outside ⟨free, p, emp, ne, w, mem, ⟨i, e⟩, old⟩

-- 引理 3。允许把已经足够的半步预算放宽到任意更大值。
theorem BW.mono {P : Position} {d e : Nat} (win : BW P d) (le : d ≤ e) : BW P e := by
  induction d generalizing P e with
  | zero => rw [BW] at win; contradiction
  | succ d ih =>
    cases e with
    | zero => omega
    | succ e =>
      have smaller : d ≤ e := Nat.le_of_succ_le_succ le
      rcases P with ⟨Y, s⟩
      cases s <;> rw [BW] at win ⊢
      · obtain ⟨m, free, last | ⟨no, tail⟩⟩ := win
        · exact ⟨m, free, .inl last⟩
        · exact ⟨m, free, .inr ⟨no, ih tail smaller⟩⟩
      · refine ⟨win.1, fun w hw => ?_⟩
        obtain ⟨no, tail⟩ := win.2 w hw
        exact ⟨no, ih tail smaller⟩

-- 引理 6。这里直接给出所有正预算的版本。
theorem BW.finish {d : Nat} (h : HasFP X black) : BW ⟨X, black⟩ (d + 1) := by
  obtain ⟨p, hp⟩ := h
  rw [BW]
  exact ⟨p, hp.1, .inl hp.finish⟩

theorem white_safe (live : Live X) (no : ¬ HasFP X white) (free : X q = none) :
    ¬ Five (put X white q) white :=
  fun win => no ⟨q, (five_iff_fp live.2 free).mp win⟩

-- 引理 7。白走 q 后不能成五，且黑恰有一个半步的预算就足够。
theorem IMM (live : Live X) (no : ¬ HasFP X white) (free : X q = none)
    (left : ∃ p, FP X black p ∧ p ≠ q) :
    ¬ Five (put X white q) white ∧ BW ⟨put X white q, black⟩ 1 := by
  obtain ⟨p, hp, ne⟩ := left
  exact ⟨white_safe live no free, BW.finish ⟨p, hp.keep free ne⟩⟩

end Gomoku
