import Lower19.BoardSpec
import LowerCore.End

/-! 任意子盘上的转移。辅助黑集直接取实局黑集，白方只需覆盖盘内的辅助白子。 -/
namespace Lower19

variable {B : Board} {P : Position B} {d n : Nat} {w y : List Point}

theorem BWB.toMB (win : BWB B P d) : BWMB B P d := by
  induction d generalizing P with
  | zero => exact False.elim win
  | succ d ih =>
    rw [BWB] at win
    rw [BWMB]
    cases ht : P.turn <;> rw [ht] at win
    · obtain ⟨m, hm, done | ⟨no, next⟩⟩ := win
      · exact ⟨m, hm, .inl done⟩
      · exact ⟨m, hm, .inr ⟨no, ih next⟩⟩
    · exact ⟨win.1, fun m hm => ih (win.2 m hm).2⟩

theorem full_draw (full : ∀ p, ¬ Vacant P p) : ¬ BWB B P d ∧ ¬ BWMB B P d := by
  suffices no : ¬ BWMB B P d from ⟨fun win => no win.toMB, no⟩
  cases d with
  | zero => exact fun win => win
  | succ d =>
    rw [BWMB]
    cases P.turn
    · rintro ⟨p,hp,_⟩; exact full p hp
    · rintro ⟨⟨p,hp⟩,_⟩; exact full p hp

theorem Five.toPlane {xs : List Point} (h : Five B xs) : LB.PlaneFive xs := by
  obtain ⟨s, δ, ⟨dir, _⟩, stones⟩ := h
  refine ⟨LB.planeLine s δ, ⟨s, δ, dir, rfl⟩, ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  exact stones ⟨i, List.mem_range.mp hi⟩

def CoversWhite (P : Position B) (w : List Point) : Prop :=
  ∀ p ∈ w, B p → p ∈ P.white

-- 若辅助应点仍是盘内空点就照走。弃权、盘外、已白三种情形均可替走。
theorem CoversWhite.reply (cover : CoversWhite P w) (play : LB.Reply P.black w y)
    (space : ∃ q, Vacant P q) :
    ∃ q, ∃ h : Vacant P q, CoversWhite (put P .white q h) (y ++ w) := by
  obtain ⟨r, hr⟩ := space
  obtain ⟨q, hq, copy⟩ : ∃ q, Vacant P q ∧ ∀ p ∈ y, B p → p ∈ q :: P.white := by
    rcases play with rfl | ⟨p, px, _, rfl⟩
    · exact ⟨r, hr, by simp⟩
    · by_cases legal : Vacant P p
      · exact ⟨p, legal, by simp⟩
      · refine ⟨r, hr, ?_⟩
        intro z hz hb
        rw [List.mem_singleton.mp hz] at hb ⊢
        apply List.mem_cons_of_mem
        exact Classical.byContradiction fun pw => legal ⟨hb, by simp [px, pw]⟩
  refine ⟨q, hq, ?_⟩
  intro p hp hb
  rcases List.mem_append.mp hp with hy | hw
  · exact copy p hy hb
  · exact List.mem_cons_of_mem _ (cover p hw hb)

/-- 任意 B 和剩余黑着数 n。实盘没有白着时，假设的黑胜已与白回合非空条件矛盾。 -/
theorem transfer_mb (turn : P.turn = .black) (cover : CoversWhite P w)
    (safe : LB.Safe LB.free LB.PlaneFive n P.black w) : ¬ BWMB B P (2*n) := by
  induction n generalizing P w with
  | zero => exact fun win => win
  | succ n ih =>
    intro win
    rw [Nat.mul_succ, BWMB, turn] at win
    obtain ⟨m, hm, result⟩ := win
    have bx : m ∉ P.black := fun h => hm.2 (List.mem_append.mpr (.inl h))
    have bw : m ∉ w := fun h => hm.2 (List.mem_append.mpr (.inr (cover m h hm.1)))
    obtain ⟨stop, y, play, next⟩ := safe m True.intro bx bw
    rcases result with five | ⟨_, white⟩
    · exact stop five.toPlane
    rw [BWMB] at white
    have after : CoversWhite (put P .black m hm) w := cover
    obtain ⟨q, hq, copy⟩ := after.reply play white.1
    exact ih rfl copy next (white.2 q hq)

end Lower19
