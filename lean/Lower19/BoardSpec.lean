import Gomoku.Spec

/-! 任意整数格子盘。与原规则一样，只在进行中的局面解释黑胜。 -/
namespace Lower19
open Gomoku (Color)

abbrev Point := Int × Int
abbrev Board := Point → Prop

-- 两个有限点集分别用列表表示。合并后无重复同时保证两色不相交。
structure Position (B : Board) where
  black : List Point
  white : List Point
  turn : Color
  inside : ∀ p ∈ black ++ white, B p
  nodup : (black ++ white).Nodup

def empty (B : Board) : Position B := ⟨[], [], .black, by simp, .nil⟩
def Vacant {B : Board} (P : Position B) (m : Point) : Prop :=
  B m ∧ m ∉ P.black ++ P.white

def put {B : Board} (P : Position B) (c : Color) (m : Point) (hm : Vacant P m) : Position B :=
  let inside : ∀ p ∈ m :: (P.black ++ P.white), B p := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | old
    · exact hm.1
    · exact P.inside p old
  let nd := List.nodup_cons.mpr ⟨hm.2, P.nodup⟩
  match c with
  | .black => ⟨m :: P.black, P.white, .white, inside, nd⟩
  | .white => ⟨P.black, m :: P.white, .black,
      fun p hp => inside p (List.perm_middle.subset hp), List.perm_middle.symm.nodup nd⟩

def point (p δ : Point) (i : Fin 5) : Point :=
  (p.1 + (i.val : Int) * δ.1, p.2 + (i.val : Int) * δ.2)
def Window (B : Board) (p δ : Point) : Prop :=
  (δ = (1,0) ∨ δ = (0,1) ∨ δ = (1,1) ∨ δ = (1,-1)) ∧ ∀ i, B (point p δ i)
def Five (B : Board) (xs : List Point) : Prop :=
  ∃ p δ, Window B p δ ∧ ∀ i, point p δ i ∈ xs

-- 预算按半步计。白必须有合法着，满盘无五为和。
def BWB (B : Board) (P : Position B) : Nat → Prop
  | 0 => False
  | d + 1 => match P.turn with
    | .black => ∃ m, ∃ h : Vacant P m, Five B (m :: P.black) ∨
        (¬ Five B (m :: P.black) ∧ BWB B (put P .black m h) d)
    | .white => (∃ w, Vacant P w) ∧ ∀ w (h : Vacant P w),
        ¬ Five B (w :: P.white) ∧ BWB B (put P .white w h) d

-- Maker–Breaker 只忽略白五，仍然不许弃权。
def BWMB (B : Board) (P : Position B) : Nat → Prop
  | 0 => False
  | d + 1 => match P.turn with
    | .black => ∃ m, ∃ h : Vacant P m, Five B (m :: P.black) ∨
        (¬ Five B (m :: P.black) ∧ BWMB B (put P .black m h) d)
    | .white => (∃ w, Vacant P w) ∧ ∀ w (h : Vacant P w), BWMB B (put P .white w h) d

end Lower19
