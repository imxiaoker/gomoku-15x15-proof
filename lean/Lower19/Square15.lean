import Lower19.BoardSpec
import LowerCore.Transfer
import LowerCore.PointFacts

/-! 经 cellPt 对照两个规格。列坐标向右，行坐标取负，起点是左上角。 -/
namespace Lower19
open Gomoku (Cell Color)
open LB (cellPt cellPt_inj)

def square15 : Board := fun p => 0 ≤ p.1 ∧ p.1 ≤ 14 ∧ -14 ≤ p.2 ∧ p.2 ≤ 0

theorem cell_inside (q : Cell) : square15 (cellPt q) := by
  simp [square15, cellPt]; omega

theorem of_inside {p : Point} (h : square15 p) : ∃ q : Cell, cellPt q = p := by
  unfold square15 at h
  refine ⟨(⟨(-p.2).toNat, by omega⟩, ⟨p.1.toNat, by omega⟩), ?_⟩
  simp [cellPt, Prod.ext_iff]; omega

namespace Square15

-- 竖窗和左下窗从原来末点读起。两个对角方向均从最左列读起。
def start : Gomoku.Window → Point
  | .row r c => (c.val, -(r.val : Int))
  | .col r c => (c.val, -(r.val : Int) - 4)
  | .downRight r c => (c.val, -(r.val : Int))
  | .downLeft r c => (c.val, -(r.val : Int) - 4)

def delta : Gomoku.Window → Point
  | .row .. => (1,0)
  | .col .. => (0,1)
  | .downRight .. => (1,-1)
  | .downLeft .. => (1,1)

def slot (w : Gomoku.Window) (i : Fin 5) : Fin 5 :=
  match w with
  | .col .. | .downLeft .. => ⟨4 - i.val, by omega⟩
  | _ => i

theorem slot_twice (w : Gomoku.Window) (i : Fin 5) : slot w (slot w i) = i := by
  cases w <;> apply Fin.ext <;> simp [slot] <;> omega

theorem image (w : Gomoku.Window) (i : Fin 5) :
    cellPt (w.cell i) = point (start w) (delta w) (slot w i) := by
  cases w <;> simp [cellPt, Gomoku.Window.cell, point, start, delta, slot] <;> omega

theorem preimage (w : Gomoku.Window) (i : Fin 5) :
    point (start w) (delta w) i = cellPt (w.cell (slot w i)) := by
  rw [image, slot_twice]

theorem window (w : Gomoku.Window) : Window square15 (start w) (delta w) := by
  constructor
  · cases w <;> simp [delta]
  · intro i; rw [preimage]; exact cell_inside _

-- 由首尾点的界还原原规格的行、列和起始格范围。
theorem window_exists {p δ : Point} (h : Window square15 p δ) :
    ∃ w, start w = p ∧ delta w = δ := by
  obtain ⟨dir, inside⟩ := h
  have lo := inside 0
  have hi := inside 4
  rcases dir with rfl | rfl | rfl | rfl <;> simp [square15, point] at lo hi
  · refine ⟨.row ⟨(-p.2).toNat, by omega⟩ ⟨p.1.toNat, by omega⟩, ?_, rfl⟩
    simp [start, Prod.ext_iff]; omega
  · refine ⟨.col ⟨(-p.2-4).toNat, by omega⟩ ⟨p.1.toNat, by omega⟩, ?_, rfl⟩
    simp [start, Prod.ext_iff]; omega
  · refine ⟨.downLeft ⟨(-p.2-4).toNat, by omega⟩ ⟨p.1.toNat, by omega⟩, ?_, rfl⟩
    simp [start, Prod.ext_iff]; omega
  · refine ⟨.downRight ⟨(-p.2).toNat, by omega⟩ ⟨p.1.toNat, by omega⟩, ?_, rfl⟩
    simp [start, Prod.ext_iff]; omega

theorem five_iff {xs : List Point} {X : Gomoku.Board} {c : Color}
    (color : ∀ q, cellPt q ∈ xs ↔ X q = some c) :
    Five square15 xs ↔ Gomoku.Five X c := by
  constructor
  · rintro ⟨p,δ,hw,h⟩
    obtain ⟨w,rfl,rfl⟩ := window_exists hw
    exact ⟨w,fun i => (color _).mp (by rw [image]; exact h _)⟩
  · rintro ⟨w,h⟩
    refine ⟨_,_,window w,fun i => ?_⟩
    rw [preimage]; exact (color _).mpr (h _)

/-- 两个颜色分别逐格对应。轮次在比较黑胜时从 P 原样取出。 -/
structure Represents (P : Position square15) (X : Gomoku.Board) : Prop where
  blackAt : ∀ q, cellPt q ∈ P.black ↔ X q = some .black
  whiteAt : ∀ q, cellPt q ∈ P.white ↔ X q = some .white

namespace Represents
variable {P : Position square15} {X : Gomoku.Board} (r : Represents P X)
include r

theorem vacant (q : Cell) : Vacant P (cellPt q) ↔ X q = none := by
  simp only [Vacant, cell_inside, true_and, List.mem_append, r.blackAt, r.whiteAt]
  cases X q with
  | none => simp
  | some c => cases c <;> simp

theorem move (c : Color) {m : Cell} (hm : Vacant P (cellPt m)) :
    Represents (put P c (cellPt m) hm) (Gomoku.put X c m) := by
  have emp := (r.vacant _).mp hm
  cases c <;> constructor <;> intro q <;> by_cases e : q = m
  all_goals
    first
    | subst q; simp [put, r.blackAt, r.whiteAt, emp]
    | have ne : cellPt q ≠ cellPt m := fun h => e (cellPt_inj h)
      simp [put, ne, Gomoku.put_other e, r.blackAt, r.whiteAt]

theorem space : (∃ p, Vacant P p) ↔ ∃ q, X q = none := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨q,rfl⟩ := of_inside h.1
    exact ⟨q, (r.vacant q).mp h⟩
  · rintro ⟨q,h⟩; exact ⟨_, (r.vacant q).mpr h⟩

/-- 两个规则在任意对应局面、任意半步预算上等价。 -/
theorem bw_iff (d : Nat) : BWB square15 P d ↔ Gomoku.BW ⟨X,P.turn⟩ d := by
  induction d generalizing X P with
  | zero => exact Iff.rfl
  | succ d ih =>
    rw [BWB]
    cases P.turn <;> rw [Gomoku.BW]
    · have step (q : Cell) (h : Vacant P (cellPt q)) :
          (Five square15 (cellPt q :: P.black) ∨
            (¬ Five square15 (cellPt q :: P.black) ∧ BWB square15 (put P .black (cellPt q) h) d)) ↔
          (Gomoku.Five (Gomoku.put X .black q) .black ∨
            (¬ Gomoku.Five (Gomoku.put X .black q) .black ∧
              Gomoku.BW ⟨Gomoku.put X .black q, .white⟩ d)) := by
        have next := r.move .black h
        have f := five_iff next.blackAt
        exact or_congr f (and_congr (not_congr f) (ih next))
      constructor
      · rintro ⟨p,h,out⟩
        obtain ⟨q,rfl⟩ := of_inside h.1
        exact ⟨q,(r.vacant q).mp h,(step q h).mp out⟩
      · rintro ⟨q,h,out⟩
        have hp := (r.vacant q).mpr h
        exact ⟨_,hp,(step q hp).mpr out⟩
    · refine and_congr r.space ⟨?_,?_⟩
      · intro all q h
        have hp := (r.vacant q).mpr h
        have next := r.move .white hp
        exact (and_congr (not_congr (five_iff next.whiteAt)) (ih next)).mp (all _ hp)
      · intro all p hp
        obtain ⟨q,rfl⟩ := of_inside hp.1
        have next := r.move .white hp
        exact (and_congr (not_congr (five_iff next.whiteAt)) (ih next)).mpr
          (all q ((r.vacant q).mp hp))

end Represents

/-- 把任意子盘规格的正方形局面读回原规格。 -/
def toPosition (P : Position square15) : Gomoku.Position :=
  ⟨fun q => if cellPt q ∈ P.black then some .black
    else if cellPt q ∈ P.white then some .white else none, P.turn⟩

theorem toPosition_rep (P : Position square15) : Represents P (toPosition P).board := by
  constructor <;> intro q
  · by_cases b : cellPt q ∈ P.black <;> simp [toPosition,b]
  · by_cases b : cellPt q ∈ P.black
    · have w : cellPt q ∉ P.white := fun h => (List.nodup_append.mp P.nodup).2.2 _ b _ h rfl
      simp [toPosition,b,w]
    · simp [toPosition,b]

-- 反向只需把原规格每一格的颜色列出，顺序不参与胜负判断。
private def grid : List Cell :=
  (List.finRange 15).flatMap fun r => (List.finRange 15).map fun c => (r,c)

private def stones (X : Gomoku.Board) (c : Color) : List Point :=
  ((grid.filter (fun q => X q == some c)).map cellPt).eraseDups

private theorem mem_stones {X : Gomoku.Board} {c : Color} {p : Point} :
    p ∈ stones X c ↔ ∃ q, X q = some c ∧ cellPt q = p := by
  have all (q : Cell) : q ∈ grid :=
    List.mem_flatMap.mpr ⟨q.1,List.mem_finRange _,List.mem_map.mpr ⟨q.2,List.mem_finRange _,rfl⟩⟩
  simp only [stones,List.mem_eraseDups,List.mem_map,List.mem_filter,all,true_and,beq_iff_eq]

def fromPosition (Q : Gomoku.Position) : Position square15 where
  black := stones Q.board .black
  white := stones Q.board .white
  turn := Q.turn
  inside := by
    intro p hp
    rcases List.mem_append.mp hp with h | h <;>
      obtain ⟨q,_,rfl⟩ := mem_stones.mp h <;> exact cell_inside q
  nodup := by
    refine List.nodup_append.mpr ⟨LB.eraseDups_nodup _, LB.eraseDups_nodup _, ?_⟩
    intro p hp z hz e
    obtain ⟨q,hq,rfl⟩ := mem_stones.mp hp
    obtain ⟨s,hs,rfl⟩ := mem_stones.mp hz
    rw [cellPt_inj e, hs] at hq
    contradiction

theorem fromPosition_rep (Q : Gomoku.Position) : Represents (fromPosition Q) Q.board := by
  constructor <;> intro q <;> simp only [fromPosition,mem_stones]
  all_goals
    exact ⟨by rintro ⟨a,h,e⟩; rwa [← cellPt_inj e],fun h => ⟨q,h,rfl⟩⟩

theorem toPosition_iff (P : Position square15) (d : Nat) :
    BWB square15 P d ↔ Gomoku.BW (toPosition P) d :=
  (toPosition_rep P).bw_iff d

theorem fromPosition_iff (Q : Gomoku.Position) (d : Nat) :
    BWB square15 (fromPosition Q) d ↔ Gomoku.BW Q d :=
  (fromPosition_rep Q).bw_iff d

theorem empty_iff (d : Nat) :
    BWB square15 (empty square15) d ↔ Gomoku.BW Gomoku.empty d :=
  (show Represents (empty square15) Gomoku.empty.board from
    by constructor <;> simp [empty, Gomoku.empty]).bw_iff d

end Square15
end Lower19
