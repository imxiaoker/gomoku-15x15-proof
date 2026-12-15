import LowerCore.End
import Gomoku.Threats

/-! §6.1。在实盘上跟随辅助防守。白方可以先在实盘上获胜。 -/
namespace LB
open Gomoku Gomoku.Color

def cellPt (q : Cell) : Pt := (q.2.val, -(q.1.val : Int))

theorem cellPt_inj {q r : Cell} (h : cellPt q = cellPt r) : q = r := by
  simp [cellPt] at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

-- 竖窗和左下窗反向读取。左下窗的列参数是最左列。
private theorem window_image (l : Window) :
    ∃ s d, LineDir d ∧ ∀ i : Fin 5, ∃ j : Fin 5, cellPt (l.cell j) = linePt s d i.val := by
  cases l with
  | row r c =>
    refine ⟨(c.val, -(r.val : Int)), (1, 0), .inl rfl, fun i => ⟨i, ?_⟩⟩
    simp [cellPt, Window.cell, linePt]
  | col r c =>
    refine ⟨(c.val, -(r.val : Int) - 4), (0, 1), .inr (.inl rfl),
      fun i => ⟨⟨4 - i.val, by omega⟩, ?_⟩⟩
    simp [cellPt, Window.cell, linePt]
    omega
  | downRight r c =>
    refine ⟨(c.val, -(r.val : Int)), (1, -1), .inr (.inr (.inr rfl)), fun i => ⟨i, ?_⟩⟩
    simp [cellPt, Window.cell, linePt]
    omega
  | downLeft r c =>
    refine ⟨(c.val, -(r.val : Int) - 4), (1, 1), .inr (.inr (.inl rfl)),
      fun i => ⟨⟨4 - i.val, by omega⟩, ?_⟩⟩
    simp [cellPt, Window.cell, linePt]
    omega

/-- 黑子与实盘一一对应。只要求盘内的辅助白子在实盘上为白。 -/
structure Sim (board : Board) (x w : PS) : Prop where
  blackAt : ∀ q, cellPt q ∈ x ↔ board q = some black
  inside : ∀ p ∈ x, ∃ q, cellPt q = p
  whiteAt : ∀ q, cellPt q ∈ w → board q = some white

namespace Sim
variable {board : Board} {x w : PS}

theorem five (s : Sim board x w) (h : Five board black) : PlaneFive x := by
  obtain ⟨l, h⟩ := h
  obtain ⟨a, d, hd, image⟩ := window_image l
  refine ⟨planeLine a d, ⟨a, d, hd, rfl⟩, ?_⟩
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
  obtain ⟨j, hj⟩ := image ⟨i, List.mem_range.mp hi⟩
  exact hj ▸ (s.blackAt _).mpr (h j)

theorem emptyAt (s : Sim board x w) {m : Cell} (hm : board m = none) :
    cellPt m ∉ x ∧ cellPt m ∉ w := by
  constructor
  · rw [s.blackAt, hm]
    simp
  · intro h
    have eq := s.whiteAt _ h
    rw [hm] at eq
    contradiction

theorem afterBlack (s : Sim board x w) {m : Cell} (hm : board m = none) :
    Sim (put board black m) (cellPt m :: x) w := by
  constructor
  · intro q
    by_cases e : q = m
    · subst q
      simp
    · have ne : cellPt q ≠ cellPt m := fun h => e (cellPt_inj h)
      simp [ne, put_other e, s.blackAt]
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · exact ⟨m, rfl⟩
    exact s.inside p old
  · intro q h
    have e : q ≠ m := fun e => (s.emptyAt hm).2 (e ▸ h)
    exact (put_other e).trans (s.whiteAt q h)

-- 辅助落点在实盘上为空时必须照走。其余情形可以用白行 BW 给出的任意空位。
private theorem choose (y : PS) (reply : Reply x w y) (space : ∃ m, board m = none) :
    ∃ m, board m = none ∧ ∀ q, cellPt q ∈ y → board q = none → q = m := by
  by_cases copy : ∃ m, board m = none ∧ cellPt m ∈ y
  · obtain ⟨m, hm, hy⟩ := copy
    refine ⟨m, hm, ?_⟩
    intro q hq _
    rcases reply with rfl | ⟨p, _, _, rfl⟩
    · contradiction
    exact cellPt_inj ((List.mem_singleton.mp hq).trans (List.mem_singleton.mp hy).symm)
  · obtain ⟨m, hm⟩ := space
    exact ⟨m, hm, fun q hq h => False.elim (copy ⟨q, h, hq⟩)⟩

theorem afterWhite (s : Sim board x w) {y : PS} (reply : Reply x w y)
    (space : ∃ m, board m = none) :
    ∃ m, board m = none ∧ Sim (put board white m) x (y ++ w) := by
  obtain ⟨m, hm, copy⟩ := choose y reply space
  refine ⟨m, hm, ?_, s.inside, ?_⟩
  · intro q
    by_cases e : q = m
    · subst q
      simp [s.blackAt, hm]
    · rw [put_other e, s.blackAt]
  · intro q h
    by_cases e : q = m
    · subst q
      exact put_same
    rw [put_other e]
    rcases List.mem_append.mp h with fresh | old
    · cases hq : board q with
      | none => exact False.elim (e (copy q fresh hq))
      | some c =>
        cases c with
        | white => rfl
        | black =>
          rcases reply with rfl | ⟨p, px, _, rfl⟩
          · contradiction
          exact False.elim (px ((List.mem_singleton.mp fresh) ▸ (s.blackAt q).mpr hq))
    · exact s.whiteAt q old

end Sim

/-- 每个实盘黑着在模拟局面上均可走时，剩余 n 个黑着的防守排除 2n 半步黑胜。 -/
theorem transfer {allow : PS → Pt → Prop}
    (allowed : ∀ b x w, Sim b x w → ∀ m, b m = none → allow x (cellPt m))
    {n : Nat} {board : Board} {x w : PS} (sim : Sim board x w)
    (safe : Safe allow PlaneFive n x w) : ¬ BW ⟨board, black⟩ (2*n) := by
  induction n generalizing board x w with
  | zero => simp [BW]
  | succ n ih =>
    intro win
    rw [Nat.mul_succ, BW] at win
    obtain ⟨m, hm, result⟩ := win
    rw [Safe] at safe
    obtain ⟨ax, aw⟩ := sim.emptyAt hm
    obtain ⟨stop, y, play, next⟩ := safe _ (allowed _ _ _ sim m hm) ax aw
    have s := sim.afterBlack hm
    rcases result with five | ⟨_, turn⟩
    · exact stop (s.five five)
    rw [BW] at turn
    obtain ⟨r, hr, sr⟩ := s.afterWhite play turn.1
    exact ih sr next (turn.2 r hr).2

theorem transfer_empty (n : Nat) :
    Safe free PlaneFive n [] [] → ¬ BW empty (2*n) := by
  have sim : Sim empty.board [] [] := by
    constructor <;> simp [empty]
  exact transfer (fun _ _ _ _ _ _ => True.intro) sim

end LB
