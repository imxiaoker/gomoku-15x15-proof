import LowerCore.Game

/-! 整数平面上的五格窗与最后两次黑着。防守引理允许任意黑方落点限制。 -/
namespace LB

def LineDir (d : Pt) : Prop :=
  d = (1, 0) ∨ d = (0, 1) ∨ d = (1, 1) ∨ d = (1, -1)

def linePt (s d : Pt) (i : Nat) : Pt :=
  (s.1 + (i : Int) * d.1, s.2 + (i : Int) * d.2)

def planeLine (s d : Pt) : PS := (List.range 5).map (linePt s d)

def PlaneWindow (l : PS) : Prop := ∃ s d, LineDir d ∧ l = planeLine s d

def PlaneFive (x : PS) : Prop := ∃ l, PlaneWindow l ∧ l ⊆ x

theorem PlaneWindow.nodup {l : PS} (hl : PlaneWindow l) : l.Nodup := by
  obtain ⟨s, d, hd, rfl⟩ := hl
  apply List.pairwise_map.mpr
  apply List.nodup_range.imp
  intro i j hij he
  apply hij
  rcases hd with rfl | rfl | rfl | rfl <;> simp [linePt] at he <;> omega

theorem PlaneWindow.length {l : PS} (hl : PlaneWindow l) : l.length = 5 := by
  obtain ⟨s, d, _, rfl⟩ := hl
  simp [planeLine]

theorem five_length {x : PS} (hx : PlaneFive x) : 5 ≤ x.length := by
  obtain ⟨l, hl, sub⟩ := hx
  exact hl.length ▸ hl.nodup.length_le_of_subset sub

/-- 窗内其余四点全黑时，指定点须为白。 -/
def FoursBlocked (x w : PS) : Prop :=
  ∀ l, PlaneWindow l → ∀ a ∈ l, (∀ z ∈ l, z ≠ a → z ∈ x) → a ∈ w

/-- 两个不同的空点构成无白窗的缺二对。 -/
structure GapPair (x w : PS) (a b : Pt) : Prop where
  ne : a ≠ b
  ax : a ∉ x
  aw : a ∉ w
  bx : b ∉ x
  bw : b ∉ w
  window : ∃ l, PlaneWindow l ∧ a ∈ l ∧ b ∈ l ∧ (∀ z ∈ l, z ≠ a → z ≠ b → z ∈ x)

variable {x w : PS}

theorem FoursBlocked.no_five (h : FoursBlocked x w) (sep : Sep x w) :
    ¬ PlaneFive x := by
  rintro ⟨l, hl, sub⟩
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l (List.ne_nil_of_length_pos (by rw [hl.length]; decide))
  exact sep (sub ha) (h l hl a ha (fun _ hz _ => sub hz))

theorem FoursBlocked.after (h : FoursBlocked x w) (sep : Sep x w)
    {p : Pt} (pw : p ∉ w) : ¬ PlaneFive (p :: x) := by
  rintro ⟨l, hl, sub⟩
  by_cases hp : p ∈ l
  · exact pw (h l hl p hp fun _ hz ne => (List.mem_cons.mp (sub hz)).resolve_left ne)
  · apply h.no_five sep
    exact ⟨l, hl, fun ⦃z⦄ hz =>
      (List.mem_cons.mp (sub hz)).resolve_left (fun e => hp (e ▸ hz))⟩

private theorem gap_of_five (h : FoursBlocked x w) (sep : Sep x w)
    {a b : Pt} (ax : a ∉ x) (aw : a ∉ w) (bx : b ∉ a :: x) (bw : b ∉ w)
    (win : PlaneFive (b :: a :: x)) : GapPair x w a b := by
  obtain ⟨l, hl, sub⟩ := win
  have ha : a ∈ l := by
    apply Classical.byContradiction
    intro miss
    apply h.after sep bw
    refine ⟨l, hl, ?_⟩
    intro z hz
    rcases List.mem_cons.mp (sub hz) with rfl | hz'
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ ((List.mem_cons.mp hz').resolve_left (fun e => miss (e ▸ hz)))
  have hb : b ∈ l := by
    apply Classical.byContradiction
    intro miss
    apply h.after sep aw
    exact ⟨l, hl, fun ⦃z⦄ hz =>
      (List.mem_cons.mp (sub hz)).resolve_left (fun e => miss (e ▸ hz))⟩
  refine ⟨fun e => bx (e ▸ List.mem_cons_self), ax, aw,
    fun e => bx (List.mem_cons_of_mem _ e), bw, l, hl, ha, hb, ?_⟩
  intro z hz na nb
  exact (List.mem_cons.mp ((List.mem_cons.mp (sub hz)).resolve_left nb)).resolve_left na

/-- 论文 §6.2，lb-end。白应只由本次黑着决定，堵住所有可能的下一手黑五。 -/
theorem lb_end {allow : PS → Pt → Prop} (sep : Sep x w) (h : FoursBlocked x w)
    (unique : ∀ a b c, GapPair x w a b → GapPair x w a c → b = c) :
    Safe allow PlaneFive 2 x w := by
  rw [Safe]
  intro a _ ax aw
  refine ⟨h.after sep aw, ?_⟩
  have block : ∃ y, Reply (a :: x) w y ∧ ∀ b, GapPair x w a b → b ∈ y := by
    by_cases gap : ∃ b, GapPair x w a b
    · obtain ⟨b, hb⟩ := gap
      have freeB : b ∉ a :: x := fun hm =>
        (List.mem_cons.mp hm).elim (fun e => hb.ne e.symm) hb.bx
      refine ⟨[b], .inr ⟨b, freeB, hb.bw, rfl⟩, ?_⟩
      exact fun c hc => List.mem_singleton.mpr (unique a c b hc hb)
    · exact ⟨[], .inl rfl, fun b hb => False.elim (gap ⟨b, hb⟩)⟩
  obtain ⟨y, hy, all⟩ := block
  refine ⟨y, hy, ?_⟩
  rw [Safe]
  intro b _ bx bw
  refine ⟨?_, [], .inl rfl, by rw [Safe]; trivial⟩
  intro win
  have bw' : b ∉ w := fun p => bw (List.mem_append.mpr (.inr p))
  exact bw (List.mem_append.mpr (.inl (all b (gap_of_five h sep ax aw bx bw' win))))

end LB
