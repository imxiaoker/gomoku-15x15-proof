import Gomoku.Layers
import Gomoku.Reach

namespace Gomoku.GKPC
open Color

-- 登记表和备忘以两色的所有 225 位为键。编号散列只用于定位槽位。
structure Key where
  blackMask : Nat
  whiteMask : Nat
  deriving DecidableEq, BEq, Repr

def Key.board (k : Key) : Board := fun p =>
  if has k.blackMask p then some black else if has k.whiteMask p then some white else none

structure Packed where
  key : Key
  free : Nat
  nb : Nat
  nw : Nat
  b : Layers
  w : Layers
  deriving Repr

def Packed.start : Packed := ⟨⟨0,0⟩, 2^225-1, 0, 0, .initial, .initial⟩

@[inline] def Packed.add (x : Packed) (c : Color) (p : Cell) : Packed :=
  let t := through p
  let s := bit p
  let free := minus x.free s
  match c with
  | black => ⟨⟨x.key.blackMask ||| s, x.key.whiteMask⟩, free, x.nb+1, x.nw,
              x.b.add t, x.w.block t⟩
  | white => ⟨⟨x.key.blackMask, x.key.whiteMask ||| s⟩, free, x.nb, x.nw+1,
              x.b.block t, x.w.add t⟩

@[inline] def Packed.fp (x : Packed) (c : Color) :=
  x.free &&& spread (match c with | black => x.b.one | white => x.w.one)

@[inline] def Packed.four (x : Packed) (c : Color) :=
  x.free &&& spread (match c with | black => x.b.two | white => x.w.two)

def Packed.sameTurn (x : Packed) (c : Color) : Bool :=
  match c with | black => x.nb == x.nw | white => x.nb == x.nw+1

structure Models (x : Packed) (X : Board) : Prop where
  blackMask : Marks x.key.blackMask (fun q => X q = some black)
  whiteMask : Marks x.key.whiteMask (fun q => X q = some white)
  free : Marks x.free (fun q => X q = none)
  nb : x.nb = stones X black
  nw : x.nw = stones X white
  b : ExactLayers X black x.b
  w : ExactLayers X white x.w

variable {X : Board} {x : Packed} {p : Cell} {a c : Color} {m : Nat}

theorem start_ok : Models Packed.start empty.board := by
  refine ⟨?_, ?_, ?_, ?_, ?_, initial_layers _, initial_layers _⟩
  · exact Codes.zero.congr fun p => by simp [empty]
  · exact Codes.zero.congr fun p => by simp [empty]
  · exact Codes.full.congr fun p => by simp [empty]
  · exact (stones_list (l:=[]) (by simp) (by simp [empty])).symm
  · exact (stones_list (l:=[]) (by simp) (by simp [empty])).symm

private theorem mask_grow (h : Marks m (fun q => X q = some c)) (p : Cell) :
    Marks (m ||| bit p) (fun q => put X c p q = some c) := by
  apply (h.union (singleton p)).congr
  intro q
  by_cases e : q = p <;> simp [put, e]

private theorem mask_keep (h : Marks m (fun q => X q = some c)) (ne : a ≠ c)
    (free : X p = none) : Marks m (fun q => put X a p q = some c) := by
  apply h.congr
  intro q
  by_cases e : q = p <;> simp [put, e, free, ne]

theorem Models.add (h : Models x X) (free : X p = none) (t : Color) :
    Models (x.add t p) (put X t p) := by
  have emp := (h.free.diff (singleton p)).congr (Q := fun q => put X t p q = none)
    fun q => empty_after.symm
  cases t with
  | black =>
    refine ⟨mask_grow h.blackMask p, mask_keep h.whiteMask (by decide) free, emp,
      ?_, ?_, h.b.add free, h.w.block free (by decide)⟩ <;>
      simp [Packed.add, h.nb, h.nw, stones_put free]
  | white =>
    refine ⟨mask_keep h.blackMask (by decide) free, mask_grow h.whiteMask p, emp,
      ?_, ?_, h.b.block free (by decide), h.w.add free⟩ <;>
      simp [Packed.add, h.nb, h.nw, stones_put free]

theorem Models.board (h : Models x X) : x.key.board = X := by
  funext p
  simp only [Key.board, has_iff h.blackMask, has_iff h.whiteMask]
  cases X p with
  | none => simp
  | some t => cases t <;> simp

theorem Models.fp (h : Models x X) (t : Color) : Marks (x.fp t) (FP X t) := by
  cases t
  · exact h.b.fp h.free
  · exact h.w.fp h.free

theorem Models.four (h : Models x X) (t : Color) : Marks (x.four t) (F4 X t) := by
  cases t
  · exact h.b.fourPoints h.free
  · exact h.w.fourPoints h.free

theorem Models.turn (h : Models x X) (t : Color) : x.sameTurn t = true ↔ Counts X t := by
  cases t <;> simp [Packed.sameTurn, h.nb, h.nw, Counts]

-- 仅在根或非恒等对称时按棋形重新构造各层，普通子着使用增量更新。
def packPart (X : Board) : List Cell → Packed
  | [] => .start
  | p :: ps =>
    let prev := packPart X ps
    match X p with
    | none => prev
    | some t => prev.add t p

def restrictBoard (X : Board) (ps : List Cell) : Board :=
  fun p => if p ∈ ps then X p else none

theorem packPart_ok (X : Board) {ps : List Cell} (nd : ps.Nodup) :
    Models (packPart X ps) (restrictBoard X ps) := by
  induction ps with
  | nil =>
    have e : restrictBoard X [] = empty.board := by funext; simp [restrictBoard, empty]
    rw [e]; exact start_ok
  | cons p ps ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have model := ih tail
    rw [packPart]
    cases h : X p with
    | none =>
      have e : restrictBoard X (p::ps) = restrictBoard X ps := by
        funext q
        by_cases hit : q = p <;> simp [restrictBoard, hit, h]
      rw [e]; exact model
    | some t =>
      have e : restrictBoard X (p::ps) = put (restrictBoard X ps) t p := by
        funext q
        by_cases hit : q = p <;> simp [restrictBoard, put, hit, h]
      rw [e]
      exact model.add (by simp [restrictBoard, fresh]) t

def pack (X : Board) := packPart X cells

theorem pack_ok (X : Board) : Models (pack X) X := by
  have e : restrictBoard X cells = X := by funext; simp [restrictBoard, mem_cells]
  have ok := packPart_ok X cells_nodup
  rw [e] at ok
  exact ok

def Packed.localize (x : Packed) (s : Sym) :=
  if s = .id then x else pack (s.inv.act x.key.board)

theorem Models.localize (h : Models x X) (s : Sym) :
    Models (x.localize s) (s.inv.act X) := by
  unfold Packed.localize
  split
  · subst s; exact h
  · rw [h.board]; exact pack_ok _

end Gomoku.GKPC
