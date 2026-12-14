/- 论文 v2 §2。只在进行中局面解释 BW。 -/
namespace Gomoku

-- §2 棋盘。行向下，列向右，均从 0 起。
abbrev Cell := Fin 15 × Fin 15
inductive Color where | black | white deriving DecidableEq
open Color

-- §2 窗口。依次为横、竖、右下、左下，共 165 + 165 + 121 + 121 个。
inductive Window where
  | row (r : Fin 15) (c : Fin 11)
  | col (r : Fin 11) (c : Fin 15)
  | downRight (r c : Fin 11)
  | downLeft (r c : Fin 11)
  deriving DecidableEq

-- §2 窗口内第 i 点。左下方向的 c 是最左列，起点在 c+4。
def Window.cell (w : Window) (i : Fin 5) : Cell :=
  let shift (a : Fin 11) (j : Fin 5) : Fin 15 := ⟨a.val + j.val, by omega⟩
  match w with
  | .row r c       => (r, shift c i)
  | .col r c       => (shift r i, c)
  | .downRight r c => (shift r i, shift c i)
  | .downLeft r c  => (shift r i, shift c ⟨4 - i.val, by omega⟩)

-- §2 棋形、局面与初态。none 表示空点，两色不能重叠。
abbrev Board := Cell → Option Color
structure Position where
  board : Board
  turn : Color
def empty : Position := ⟨fun _ => none, black⟩

-- §2 落子。合法性由 BW 中的空点条件保证。
def put (X : Board) (c : Color) (p : Cell) : Board :=
  fun q => if q = p then some c else X q

-- §2 规则 2。长连也包含同色窗口。进行中指双方均无五连。
def Five (X : Board) (c : Color) : Prop := ∃ w : Window, ∀ i, X (w.cell i) = some c
def Live (X : Board) : Prop := ¬ Five X black ∧ ¬ Five X white

-- §2 定义 1 与规则 1–3。无弃权，白方也必须有合法着，满盘无五为和。
def BW : Position → Nat → Prop
  | _, 0 => False
  | ⟨X, .black⟩, d + 1 => ∃ m, X m = none ∧
      (Five (put X black m) black ∨
       (¬ Five (put X black m) black ∧ BW ⟨put X black m, white⟩ d))
  | ⟨X, .white⟩, d + 1 => (∃ w, X w = none) ∧
      ∀ w, X w = none → ¬ Five (put X white w) white ∧ BW ⟨put X white w, black⟩ d

-- 论文的上界命题。此处只陈述目标。
def Upper33 : Prop := BW empty 33

end Gomoku
