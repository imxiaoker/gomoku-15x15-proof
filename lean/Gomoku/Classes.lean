import Gomoku.Soundness
import Gomoku.Windows

namespace Gomoku
open Color

def center : Cell := (7, 7)
def first : Board := put empty.board black center
def classRoot (w : Cell) : Position := ⟨put first white w, black⟩
def syms : List Sym := [.id, .cw, .half, .ccw, .lr, .ud, .diag, .anti]

-- 论文 §3。行号向下递增，代表点相对天元向右 a、向上 b，满足 0 ≤ a ≤ b 且 b ≥ 1。
def isRep (p : Cell) : Bool :=
  decide (p.1.val < 7 ∧ 7 ≤ p.2.val ∧ p.1.val + p.2.val ≤ 14)
def reps := cells.filter isRep

theorem rep_count : reps.length = 35 := by decide +kernel
theorem reply_count : (cells.erase center).length = 224 := by decide +kernel
theorem rep_iff {p : Cell} : p ∈ reps ↔ isRep p = true := by simp [reps, mem_cells]

-- 逐点内核判定，不读外部映射表，不使用原生计算。
set_option maxHeartbeats 2000000 in
theorem orbit_test : cells.all (fun p =>
    p == center || syms.any (fun s => isRep (s.cell p))) = true := by decide +kernel

theorem orbit_cover (p : Cell) (ne : p ≠ center) : ∃ s : Sym, s.cell p ∈ reps := by
  have h := List.all_eq_true.mp orbit_test p (mem_cells p)
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨s, _, hit⟩ := h.resolve_left ne
  exact ⟨s, rep_iff.mpr hit⟩

set_option maxHeartbeats 2000000 in
theorem orbit_disjoint : reps.all (fun p => syms.all (fun s =>
    !isRep (s.cell p) || s.cell p == p)) = true := by decide +kernel

theorem reps_nodup : reps.Nodup := List.Pairwise.filter _ cells_nodup

theorem unique_rep {w : Cell} (s : Sym) (h : w ∈ reps) (k : s.cell w ∈ reps) :
    s.cell w = w := by
  have mem : s ∈ syms := by cases s <;> simp [syms]
  have a := List.all_eq_true.mp (List.all_eq_true.mp orbit_disjoint w h) s mem
  simpa [rep_iff.mp k] using a

theorem Sym.fixed (s : Sym) : s.cell center = center := by cases s <;> rfl

theorem Sym.fixedFirst (s : Sym) : s.act first = first := by
  have h : s.act empty.board = empty.board := rfl
  unfold first
  rw [← s.on_put, h, s.fixed]

theorem class_symmetry (s : Sym) (w : Cell) (b : Nat) :
    BW (classRoot (s.cell w)) b ↔ BW (classRoot w) b := by
  unfold classRoot
  have eq := s.on_put first white w
  rw [s.fixedFirst] at eq
  rw [eq, s.bw]

-- 第一手后不可能黑五，第二手后不可能白五。仅有一颗同色棋子时，
-- 窗口第 0 点和第 1 点不可能同时是这颗子。
theorem singleStone {X : Board} {a : Cell} {c : Color}
    (only : ∀ p, X p = some c → p = a) : ¬ Five X c := by
  rintro ⟨w, hw⟩
  have impossible : (0 : Fin 5) = 1 :=
    cell_injective w ((only _ (hw 0)).trans (only _ (hw 1)).symm)
  contradiction

theorem first_short : ¬ Five first black := by
  apply singleStone (a := center)
  intro p hp
  by_cases e : p = center
  · exact e
  simp [first, put, empty, e] at hp

theorem reply_short (w : Cell) : ¬ Five (put first white w) white := by
  apply singleStone (a := w)
  intro p hp
  by_cases e : p = w
  · exact e
  rw [put_other e] at hp
  by_cases h : p = center <;> simp [first, put, empty, h] at hp

-- 论文 v2 引理 3，使用任何共同上界 b。预算从两手之后回推至空盘。
theorem class_reduction {b : Nat}
    (classes : ∀ w ∈ reps, ∃ d, d ≤ b ∧ BW (classRoot w) d) :
    BW empty (2+b) := by
  rw [Nat.add_comm]
  change BW ⟨empty.board, black⟩ (b+1+1)
  rw [BW]
  refine ⟨center, rfl, .inr ⟨first_short, ?_⟩⟩
  change BW ⟨first, white⟩ (b+1)
  rw [BW]
  refine ⟨⟨(0,0), rfl⟩, fun w hw => ⟨reply_short w, ?_⟩⟩
  have ne := (empty_after.mp hw).2
  obtain ⟨s, hit⟩ := orbit_cover w ne
  obtain ⟨d, le, win⟩ := classes _ hit
  exact ((class_symmetry s w d).mp win).mono le

-- 这里只得到条件定理。位置、轮走方和界共同约束证书内容。
def MatchesClass (C : Certificate) (w : Cell) : Prop :=
  C.board = (classRoot w).board ∧ C.turn = black ∧
  ∃ u, C.nodes[C.root.id]? = some u ∧ u.bound ≤ 31

theorem class_bound {C : Certificate} {w : Cell} {Z : Registry}
    (ok : Accepted C Z) (matchesRoot : MatchesClass C w) :
    ∃ d, d ≤ 31 ∧ BW (classRoot w) d := by
  obtain ⟨board, turn, u, node, small⟩ := matchesRoot
  have win := ok.root node
  rw [board, turn] at win
  exact ⟨u.bound, small, win⟩

theorem upper33_of_classes (roots : ∀ w ∈ reps, ∃ d, d ≤ 31 ∧ BW (classRoot w) d) :
    Upper33 := class_reduction roots

theorem upper33_of_accepted (data : ∀ w ∈ reps, ∃ C Z, Accepted C Z ∧ MatchesClass C w) :
    Upper33 := by
  apply upper33_of_classes
  intro w hw
  obtain ⟨C, Z, ok, matchRoot⟩ := data w hw
  exact class_bound ok matchRoot

end Gomoku
