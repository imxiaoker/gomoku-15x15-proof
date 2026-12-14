import Gomoku.Templates
import Gomoku.Classes

namespace Gomoku.GKPC
open Color

def isFive (X : Board) (t : Color) :=
  windows.any fun w => (List.finRange 5).all fun i => decide (X (w.cell i) = some t)

theorem isFive_ok (X : Board) (t : Color) : isFive X t = true ↔ Five X t := by
  simp [isFive, List.any_eq_true, List.all_eq_true, mem_windows, Five]

def rootTest (C : Certificate) : Bool :=
  decide C.blacks.Nodup && decide C.whites.Nodup &&
  C.blacks.all (fun p => decide (p ∉ C.whites)) &&
  decide (C.blacks.length = C.whites.length ∨ C.blacks.length = C.whites.length + 1) &&
  !isFive C.board black && !isFive C.board white

theorem rootTest_ok (C : Certificate) : rootTest C = true ↔ C.RootOK := by
  simp [rootTest, Certificate.RootOK, Live, List.all_eq_true, ← Bool.not_eq_true,
    isFive_ok, and_assoc]

def classTest (C : Certificate) (w : Cell) : Bool :=
  decide (C.blacks = [center] ∧ C.whites = [w] ∧ w ≠ center) &&
    match C.nodes[C.root.id]? with
    | some u => decide (u.bound ≤ 31)
    | none => false

theorem classTest_ok {C : Certificate} {w : Cell} (a : classTest C w = true) :
    MatchesClass C w := by
  unfold classTest at a
  obtain ⟨b, small⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨hb,hw,ne⟩ := of_decide_eq_true b
  refine ⟨?_,by simp [Certificate.turn,hb,hw],?_⟩
  · funext p
    by_cases e : p = w
    · subst p; simp [classRoot,put,Certificate.board,hb,hw,ne]
    · simp [classRoot, first, empty, put, Certificate.board, hb, hw, e]
  · split at small
    · rename_i u hu
      exact ⟨u,hu,of_decide_eq_true small⟩
    · contradiction

def testBody (x : Packed) (cap b : Nat) : Body → Test
  | .M m W =>
    if has x.free m then
      if has (x.fp black) m then
        answer (W.line.isEmpty && W.templates.isEmpty && W.replies.isEmpty)
      else checkWhite (x.add black m) cap ((b : Int)-1) W
    else answer false
  | .V => search (vcfDepth ((b : Int)+1) cap) x
  | .W W => checkWhite x cap b W

def checkNode (x : Packed) (cap : Nat) (u : Node) : Test :=
  if x.sameTurn u.body.turn then testBody x cap u.bound u.body else answer false

theorem checkNode_ok {x : Packed} {X : Board} {cap : Nat} {u : Node} (h : Models x X) :
    Solves (checkNode x cap u) (Checked cap X u) := by
  rcases u with ⟨b,B⟩
  unfold checkNode Checked
  simp only [h.turn]
  split
  · rename_i good
    rw [and_iff_right ((h.turn _).mp good)]
    cases B with
    | V => exact search_ok _ h
    | W part => exact checkWhite_ok h
    | M m W =>
      rw [testBody]
      by_cases legal : X m = none
      · rw [ite_eq_left ((has_iff h.free _).mpr legal)]
        by_cases win : FP X black m
        · rw [ite_eq_left ((has_iff (h.fp black) _).mpr win)]
          apply solved
          simp [legal,win,WhitePart.Empty,and_assoc]
        · rw [ite_eq_right (fun a => win ((has_iff (h.fp black) _).mp a))]
          apply (checkWhite_ok (W:=W) (cap:=cap) (β:=(b:Int)-1) (h.add legal black)).congr
          simp [legal,win]
      · rw [ite_eq_right (fun a => legal ((has_iff h.free _).mp a))]
        exact no (fun a => legal a.1)
  · rename_i bad
    exact no (fun a => bad ((h.turn _).mpr a.1))

end Gomoku.GKPC
