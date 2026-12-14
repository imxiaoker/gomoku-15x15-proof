import Gomoku.Windows
import Gomoku.Threats

namespace Gomoku.GKPC

-- 非受阻窗口按空点数分层。该定义只用来证明增量算法，不参与运行时计算。
def squares (w : Window) := (List.finRange 5).map w.cell
def holes (X : Board) (w : Window) := (squares w).filter fun p => (X p).isNone
def OpenFor (X : Board) (c : Color) (w : Window) : Prop :=
  ∀ p ∈ squares w, X p = none ∨ X p = some c
def Need (X : Board) (c : Color) (k : Nat) (w : Window) : Prop :=
  OpenFor X c w ∧ (holes X w).length = k

variable {X : Board} {a c : Color} {p q : Cell} {w : Window} {k : Nat}

theorem mem_squares : p ∈ squares w ↔ ∃ i, w.cell i = p := by simp [squares]
theorem mem_holes : p ∈ holes X w ↔ p ∈ squares w ∧ X p = none := by simp [holes]
theorem nodup_squares (w : Window) : (squares w).Nodup :=
  List.pairwise_map.mpr ((List.nodup_finRange 5).imp fun {_ _} h e => h (cell_injective w e))
theorem nodup_holes (X : Board) (w : Window) : (holes X w).Nodup :=
  List.Pairwise.filter _ (nodup_squares w)

theorem need_le (h : Need X c k w) : k ≤ 5 := by
  have le : (holes X w).length ≤ (squares w).length := List.length_filter_le _ _
  rw [h.2] at le
  simpa [squares] using le

theorem need_start (w : Window) (c : Color) (k : Nat) :
    Need empty.board c k w ↔ 5 = k := by
  have e : holes empty.board w = squares w := List.filter_eq_self.mpr fun _ _ => rfl
  unfold Need; rw [e]; simp [OpenFor, empty, squares]

theorem need_put (free : X p = none) :
    Need (put X a p) c k w ↔
    (Need X c k w ∧ p ∉ squares w) ∨
    (Need X c (k+1) w ∧ p ∈ squares w ∧ a = c) := by
  by_cases touches : p ∈ squares w
  · have perm : (holes X w).Perm (p :: holes (put X a p) w) := by
      have ne : p ∉ holes (put X a p) w := by simp [mem_holes]
      apply (List.perm_ext_iff_of_nodup (nodup_holes X w)
        (List.nodup_cons.mpr ⟨ne, nodup_holes _ _⟩)).mpr
      intro q
      by_cases e : q = p
      · subst q; simp [mem_holes, free, touches]
      · simp [mem_holes, empty_after, e]
    have sizes := perm.length_eq
    rw [List.length_cons] at sizes
    simp only [Need, touches, not_true, and_false, false_or, true_and, sizes, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨clean, len⟩
      have h := clean p touches
      simp at h
      refine ⟨⟨?_, len⟩, h⟩
      intro q mem
      by_cases eq : q = p
      · exact .inl (eq.symm ▸ free)
      simpa only [put_other eq] using clean q mem
    · rintro ⟨⟨clean, len⟩, rfl⟩
      refine ⟨?_, len⟩
      intro q mem
      by_cases eq : q = p
      · simp [eq]
      rw [put_other eq]
      exact clean q mem
  · have same (q) (hq : q ∈ squares w) : put X a p q = X q :=
      put_other (fun eq => touches (eq ▸ hq))
    have op : OpenFor (put X a p) c w ↔ OpenFor X c w := by
      unfold OpenFor
      exact forall_congr' fun q => forall_congr' fun hq => by rw [same q hq]
    have len : (holes (put X a p) w).length = (holes X w).length := by
      apply List.Perm.length_eq
      apply (List.perm_ext_iff_of_nodup (nodup_holes _ _) (nodup_holes _ _)).mpr
      intro q; rw [mem_holes, mem_holes]; exact and_congr_right fun hq => by rw [same q hq]
    simp [Need, op, len, touches]

theorem need_one :
    FP X c p ↔ X p = none ∧ ∃ w, Need X c 1 w ∧ p ∈ squares w := by
  constructor
  · rintro ⟨free, t, hit, other⟩
    have hp := mem_squares.mpr hit
    refine ⟨free, t, ⟨?_, ?_⟩, hp⟩
    · intro q hq
      obtain ⟨i, rfl⟩ := mem_squares.mp hq
      by_cases e : t.cell i = p
      · exact .inl (e.symm ▸ free)
      exact .inr (other i e)
    · have perm : (holes X t).Perm [p] := by
        apply (List.perm_ext_iff_of_nodup (nodup_holes _ _) (by simp)).mpr
        intro q
        simp only [mem_holes, List.mem_singleton]
        refine ⟨?_, fun e => e.symm ▸ ⟨hp,free⟩⟩
        rintro ⟨mem, emp⟩
        obtain ⟨i, rfl⟩ := mem_squares.mp mem
        by_cases e : t.cell i = p
        · exact e
        rw [other i e] at emp; contradiction
      exact perm.length_eq
  · rintro ⟨free, t, ⟨clean, len⟩, hit⟩
    refine ⟨free, t, mem_squares.mp hit, fun i ne => ?_⟩
    have mem : t.cell i ∈ squares t := mem_squares.mpr ⟨i, rfl⟩
    have perm := List.perm_cons_erase (mem_holes.mpr ⟨hit, free⟩)
    have l := perm.length_eq
    rw [len, List.length_cons] at l
    have zero : (holes X t).erase p = [] := List.eq_nil_of_length_eq_zero (by omega)
    apply (clean _ mem).resolve_left
    intro e
    have incl := perm.mem_iff.mp (mem_holes.mpr ⟨mem, e⟩)
    simp [zero, ne] at incl

theorem need_two :
    F4 X c p ↔ X p = none ∧ ∃ w, Need X c 2 w ∧ p ∈ squares w := by
  constructor
  · rintro ⟨free, q, emp, ne, v, hq, hp, other⟩
    have mq := mem_squares.mpr hq
    have mp := mem_squares.mpr hp
    refine ⟨free, v, ⟨?_, ?_⟩, mp⟩
    · intro z hz
      obtain ⟨i, rfl⟩ := mem_squares.mp hz
      by_cases a : v.cell i = q
      · exact .inl (a.symm ▸ emp)
      by_cases b : v.cell i = p
      · exact .inl (b.symm ▸ free)
      exact .inr (other i a b)
    · have perm : (holes X v).Perm [q,p] := by
        apply (List.perm_ext_iff_of_nodup (nodup_holes _ _) (by simp [ne])).mpr
        intro z
        simp only [mem_holes, List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ⟨mem, emptyAt⟩
          obtain ⟨i, rfl⟩ := mem_squares.mp mem
          by_cases a : v.cell i = q
          · exact .inl a
          by_cases b : v.cell i = p
          · exact .inr b
          rw [other i a b] at emptyAt; contradiction
        · rintro (rfl | rfl)
          · exact ⟨mq, emp⟩
          · exact ⟨mp, free⟩
      exact perm.length_eq
  · rintro ⟨free, v, ⟨clean, len⟩, hit⟩
    have perm := List.perm_cons_erase (mem_holes.mpr ⟨hit, free⟩)
    have l := perm.length_eq
    rw [len, List.length_cons] at l
    obtain ⟨q, tail⟩ := List.length_eq_one_iff.mp
      (show ((holes X v).erase p).length = 1 by omega)
    have hq : q ∈ (holes X v).erase p := by simp [tail]
    obtain ⟨ne, member⟩ := (nodup_holes X v).mem_erase_iff.mp hq
    obtain ⟨mq, emp⟩ := mem_holes.mp member
    refine ⟨free, q, emp, ne, v, mem_squares.mp mq, mem_squares.mp hit, fun i a b => ?_⟩
    have hi : v.cell i ∈ squares v := mem_squares.mpr ⟨i, rfl⟩
    apply (clean _ hi).resolve_left
    intro e
    have incl := perm.mem_iff.mp (mem_holes.mpr ⟨hi, e⟩)
    simp [tail, a, b] at incl

end Gomoku.GKPC
