import LowerCore.LocalStep
import LowerCore.EvalProof
import Lower19.Check19

/-! §6.4。白一固定在首黑右下。七个相邻黑二逐一检验，其余黑二由局部化覆盖。 -/
namespace LB
open EV

variable {ix : Index} {c : Goal} {rows : List (Pt × Pt)} {rs : Records}

private theorem white_sep {b : Pt} (bw : b ≠ firstWhite) :
    Sep (sortPts [O, b]) [firstWhite] := by
  intro p hp hw
  have ne : firstWhite ≠ O := by decide
  have eq := List.mem_singleton.mp hw
  simp [eq, ne, Ne.symm bw] at hp

-- 不按白子顺序区分局面。求值时先列白一，Reply 的语义则将白二置于首位。
private theorem swap_whites {x : PS} {w y : Pt} (model : Model 3 ix c)
    (h : Post ix c x [w, y]) : Post ix c x [y, w] := by
  have move : [w, y] ⊆ [y, w] := by simp
  cases ix with
  | top t =>
    intro a ha
    obtain ⟨p, hp, hw⟩ := h a ha
    exact ⟨p, hp, move hw⟩
  | prev t =>
    intro e he
    exact passed_mon (model.child_mon he) _ _ (fun _ _ hz => move hz) (h e he)

private theorem near (model : Model 3 ix c)
    (sevenOK : seven ix rows = true) {b : Pt} (hb : b ∈ neighbors) (bw : b ≠ firstWhite) :
    Can ix c (sortPts [O, b]) [firstWhite] := by
  have row := List.all_eq_true.mp sevenOK b hb
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at row
  obtain ⟨⟨_, y⟩, _, _, good⟩ := row.resolve_left bw
  simp only [openOK, Bool.and_eq_true, bne_iff_ne] at good
  obtain ⟨⟨⟨yo, yb⟩, yw⟩, checked⟩ := good
  have sep : Sep (sortPts [O, b]) [firstWhite, y] := by
    intro p hp hw
    rcases List.mem_cons.mp hw with e | e
    · exact white_sep bw hp (List.mem_singleton.mpr e)
    · have eq := List.mem_singleton.mp e
      simp [eq, yo, yb] at hp
  unfold Can
  rw [sep_diff (white_sep bw)]
  refine ⟨[y], .inr ⟨y, by simp [yo, yb], by simpa using yw, rfl⟩, ?_⟩
  exact swap_whites model ((allPass_correct model _ _ sep).mp checked)

-- 一个有向记录放入两个黑点，锚点只能是首黑或黑二，故两个方向都要检查。
private theorem adjacent {v z b : Pt} (hv : v ∈ pairDirs)
    (sub : tr [O, v] z ⊆ sortPts [O, b]) : b ∈ neighbors := by
  have dirs : v ≠ O ∧ v ∈ neighbors ∧ minus O v ∈ neighbors := by
    simp only [pairDirs, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> decide
  have left : z ∈ sortPts [O, b] := sub (by simp)
  have right : plus v z ∈ sortPts [O, b] := sub (by simp)
  have ne : plus v z ≠ z := fun e => dirs.1 (plus_eq_plus.mp (e.trans (O_plus z).symm))
  simp only [mem_sortPts, List.mem_cons, List.not_mem_nil, or_false] at left right
  rcases left with rfl | rfl
  · have eq := right.resolve_left ne
    rw [plus_O] at eq
    exact eq ▸ dirs.2.1
  · have eq := right.resolve_right ne
    have back : minus O v = z := by
      rw [← eq]
      apply Prod.ext <;> simp [minus, plus] <;> omega
    exact back ▸ dirs.2.2

private theorem far (complete : Complete 2 ix c rs) (ends : endsOK rs = true)
    {b : Pt} (hb : b ∉ neighbors) (bw : b ≠ firstWhite) :
    Can ix c (sortPts [O, b]) [firstWhite] := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨r, hr, z, sub, _⟩ :=
    complete _ _ (sortPts_sortPts _) (sort_length [O, b]) (white_sep bw) bad
  obtain ⟨v, hv, he⟩ := List.any_eq_true.mp (List.all_eq_true.mp ends r hr)
  rw [beq_iff_eq.mp he] at sub
  exact hb (adjacent hv sub)

theorem opening (model : Model 3 ix c) (complete : Complete 2 ix c rs)
    (ends : endsOK rs = true) (sevenOK : seven ix rows = true) (a : Pt) :
    ∃ y, Reply [a] [] y ∧ ∀ b, b ∉ [a] → b ∉ y → Can ix c (sortPts [b, a]) y := by
  have ne : plus firstWhite a ≠ a :=
    fun e => (show firstWhite ≠ O by decide) (plus_eq_plus.mp (e.trans (O_plus a).symm))
  refine ⟨[plus firstWhite a], .inr ⟨_, by simpa using ne, by simp, rfl⟩, ?_⟩
  intro b _ legal
  have bw : minus b a ≠ firstWhite := by
    intro h
    apply legal
    rw [← h, plus_minus]
    exact List.mem_singleton_self _
  have can : Can ix c (sortPts [O, minus b a]) [firstWhite] := by
    by_cases h : minus b a ∈ neighbors
    · exact near model sevenOK h bw
    · exact far complete ends h bw
  have shifted := can_tr (white_sep bw) can a
  rw [← sortPts_tr] at shifted
  have eq : sortPts (tr [O, minus b a] a) = sortPts [b, a] := by
    apply sortPts_eq
    intro p
    simp [tr, or_comm]
  rw [eq] at shifted
  exact shifted

end LB
