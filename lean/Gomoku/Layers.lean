import Gomoku.Bits
import Gomoku.Slots

namespace Gomoku.GKPC

-- 两个常量表都由规格的窗口枚举生成，无外部查表数据。
def windowAt (i : Nat) : Window := windows[i]?.getD (.row 0 0)
abbrev Groups := Codes 572 windowAt

theorem has_index (w : Window) : ∃ i, i < 572 ∧ windowAt i = w := by
  obtain ⟨i, h, eq⟩ := List.mem_iff_getElem.mp (mem_windows w)
  exact ⟨i, window_count ▸ h, by simp [windowAt, List.getElem?_eq_getElem h, eq]⟩

def tabulate (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (if p n then flag n else 0) ||| tabulate p n

theorem on_tabulate (p : Nat → Bool) (i n : Nat) :
    On (tabulate p n) i ↔ i < n ∧ p i = true := by
  induction n with
  | zero => simp [tabulate, On]
  | succ n ih =>
    rw [tabulate, on_or, ih]
    by_cases e : p n = true
    · rw [ite_eq_left e, on_flag]; grind
    · have z : ¬ On 0 i := by simp [On]
      simp only [e, Bool.false_eq_true, ↓reduceIte, z, false_or]
      grind

def throughTable : Array Nat := Array.ofFn fun p : Fin 225 =>
  tabulate (fun i => decide (atId p.val ∈ squares (windowAt i))) 572

@[inline] def through (p : Cell) := throughTable[cellId p]?.getD 0

theorem through_ok (p : Cell) : Groups (through p) (fun w => p ∈ squares w) := by
  intro i
  simp only [through, throughTable, Array.getElem?_ofFn, id_lt p, ↓reduceDIte,
    Option.getD_some, at_index]
  rw [on_tabulate]
  simp

def bitsOf (ps : List Cell) := ps.foldr (fun p m => bit p ||| m) 0

theorem bitsOf_ok (ps : List Cell) : Marks (bitsOf ps) (fun p => p ∈ ps) := by
  induction ps with
  | nil => exact Codes.zero.congr fun p => by simp
  | cons p ps ih =>
    exact ((singleton p).union ih).congr fun q => List.mem_cons.symm

def squareTable : Array Nat := Array.ofFn fun i : Fin 572 => bitsOf (squares (windowAt i.val))

theorem squareTable_ok {i : Nat} (lt : i < 572) :
    Marks (squareTable[i]?.getD 0) (fun p => p ∈ squares (windowAt i)) := by
  simp only [squareTable, Array.getElem?_ofFn, lt, ↓reduceDIte, Option.getD_some]
  exact bitsOf_ok _

@[inline] def spread (m : Nat) := gather squareTable 572 m

theorem spread_ok {m : Nat} {P : Window → Prop} (h : Groups m P) :
    Marks (spread m) (fun p => ∃ w, P w ∧ p ∈ squares w) := by
  intro i
  rw [spread, on_gather h.bound]
  constructor
  · rintro ⟨j, hit, hasCell⟩
    obtain ⟨jlt, prop⟩ := (h j).mp hit
    obtain ⟨ilt, mem⟩ := (squareTable_ok jlt i).mp hasCell
    exact ⟨ilt, windowAt j, prop, mem⟩
  · rintro ⟨ilt, w, prop, mem⟩
    obtain ⟨j, jlt, rfl⟩ := has_index w
    exact ⟨j, (h j).mpr ⟨jlt, prop⟩, (squareTable_ok jlt i).mpr ⟨ilt, mem⟩⟩

-- 每个方向的所有窗口同存于 572 位。字段 k 表示尚缺 k 子且没有被对方堵住的窗口。
structure Layers where
  one : Nat
  two : Nat
  three : Nat
  four : Nat
  five : Nat
  deriving Repr

def Layers.initial : Layers := ⟨0, 0, 0, 0, 2^572-1⟩
@[inline] def advance (now prior touched : Nat) :=
  minus now touched ||| (prior &&& touched)

@[inline] def Layers.add (l : Layers) (m : Nat) : Layers :=
  ⟨advance l.one l.two m, advance l.two l.three m,
   advance l.three l.four m, advance l.four l.five m, minus l.five m⟩

@[inline] def Layers.block (l : Layers) (m : Nat) : Layers :=
  ⟨minus l.one m, minus l.two m, minus l.three m, minus l.four m, minus l.five m⟩

structure ExactLayers (X : Board) (c : Color) (l : Layers) : Prop where
  one : Groups l.one (Need X c 1)
  two : Groups l.two (Need X c 2)
  three : Groups l.three (Need X c 3)
  four : Groups l.four (Need X c 4)
  five : Groups l.five (Need X c 5)

variable {X : Board} {c a : Color} {p : Cell} {l : Layers} {m n k : Nat}

set_option exponentiation.threshold 600 in
theorem initial_layers (c : Color) : ExactLayers empty.board c Layers.initial := by
  constructor
  · exact Codes.zero.congr fun w => by simp [need_start]
  · exact Codes.zero.congr fun w => by simp [need_start]
  · exact Codes.zero.congr fun w => by simp [need_start]
  · exact Codes.zero.congr fun w => by simp [need_start]
  · exact Codes.full.congr fun w => by simp [need_start]

private theorem advance_ok (free : X p = none) (now : Groups m (Need X c k))
    (prior : Groups n (Need X c (k+1))) :
    Groups (advance m n (through p)) (Need (put X c p) c k) :=
  ((now.diff (through_ok p)).union (prior.inter (through_ok p))).congr fun w => by
    rw [need_put free]; simp

private theorem block_ok (free : X p = none) (diff : a ≠ c)
    (now : Groups m (Need X c k)) :
    Groups (minus m (through p)) (Need (put X a p) c k) :=
  (now.diff (through_ok p)).congr fun w => by rw [need_put free]; simp [diff]

theorem ExactLayers.add (h : ExactLayers X c l) (free : X p = none) :
    ExactLayers (put X c p) c (l.add (through p)) := by
  refine ⟨advance_ok free h.one h.two, advance_ok free h.two h.three,
    advance_ok free h.three h.four, advance_ok free h.four h.five, ?_⟩
  apply (h.five.diff (through_ok p)).congr
  intro w
  have impossible : ¬ Need X c (5+1) w := fun s => by have := need_le s; omega
  rw [need_put free]
  simp [impossible]

theorem ExactLayers.block (h : ExactLayers X c l) (free : X p = none) (diff : a ≠ c) :
    ExactLayers (put X a p) c (l.block (through p)) :=
  ⟨block_ok free diff h.one, block_ok free diff h.two, block_ok free diff h.three,
   block_ok free diff h.four, block_ok free diff h.five⟩

theorem ExactLayers.fp (h : ExactLayers X c l) (free : Marks m (fun q => X q = none)) :
    Marks (m &&& spread l.one) (FP X c) :=
  (free.inter (spread_ok h.one)).congr fun _ => need_one.symm

theorem ExactLayers.fourPoints (h : ExactLayers X c l) (free : Marks m (fun q => X q = none)) :
    Marks (m &&& spread l.two) (F4 X c) :=
  (free.inter (spread_ok h.two)).congr fun _ => need_two.symm

end Gomoku.GKPC
