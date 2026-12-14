import Gomoku.Certificate

/-! GKPC v1.1 §3。先完整解析，检查尾字节和结构约束，根局面的棋义另在遍历前核对。 -/
namespace Gomoku.GKPC

def decodeCell (x : Nat) : Option Cell :=
  if h : x < 225 then some (⟨x / 15, by omega⟩, ⟨x % 15, by omega⟩) else none

theorem decodeCell_id (p : Cell) : decodeCell (cellId p) = some p := by
  rcases p with ⟨r, c⟩
  have ok : 15*r.val + c.val < 225 := by omega
  simp [cellId, decodeCell, ok, Fin.ext_iff] <;> omega

def decodeSym : Nat → Option Sym
  | 0 => some .id
  | 1 => some .cw
  | 2 => some .half
  | 3 => some .ccw
  | 4 => some .lr
  | 5 => some .ud
  | 6 => some .diag
  | 7 => some .anti
  | _ => none

-- 每一层都检查，包括遍历永不尝试的子模板。
def templateDec : (depth : Nat) → (t : Template) → Decidable (Template.Valid depth t)
  | 0, t => isFalse (by simp [Template.Valid])
  | n+1, .mk d L S => by
    rw [Template.Valid]
    letI : ∀ v, Decidable (Template.Valid n v) := templateDec n
    infer_instance

instance (W : WhitePart) (n : Nat) : Decidable (W.WF n) := by
  unfold WhitePart.WF
  letI : ∀ v, Decidable (Template.Valid 4 v) := templateDec 4
  infer_instance

instance (u : Node) (n : Nat) : Decidable (u.WF n) := by
  rcases u with ⟨b, body⟩
  cases body <;> simp only [Node.WF] <;> infer_instance

instance (C : Certificate) : Decidable C.WF := by
  unfold Certificate.WF
  infer_instance

namespace Parse
abbrev Reader := StateT Nat Option

@[inline] def byte (b : ByteArray) : Reader Nat := do
  let i ← get
  if h : i < b.size then
    set (i+1)
    return b[i].toNat
  else failure

@[inline] def cell (b : ByteArray) : Reader Cell := do
  let some p := decodeCell (← byte b) | failure
  return p

def word (b : ByteArray) : Reader Nat := do
  let lo ← byte b
  let a ← byte b
  let c ← byte b
  let hi ← byte b
  return lo + 256*a + 65536*c + 16777216*hi

def varint (b : ByteArray) : Reader Nat := do
  let mut v := 0
  for i in [:5] do
    let x ← byte b
    v := v + ((x % 128) <<< (7*i))
    if x < 128 then
      guard (i = 0 ∨ x ≠ 0)
      guard (v < 2^32)
      return v
  failure

def points (b : ByteArray) (n : Nat) : Reader (List Cell) := do
  let mut ps := []
  for _ in [:n] do ps := (← cell b) :: ps
  return ps.reverse

def line (b : ByteArray) : Reader (List Cell) := do
  let n ← byte b
  guard (n ≤ 32)
  points b n

-- 第五层的零计数字节也必须读取，非零即拒绝。
def templates (b : ByteArray) : Nat → Reader (List Template)
  | 0 => do
    guard ((← byte b) = 0)
    return []
  | k+1 => do
    let n ← byte b
    guard (n ≤ 4)
    let mut ts := []
    for _ in [:n] do
      let d ← cell b
      let L ← line b
      let sub ← templates b k
      ts := Template.mk d L sub :: ts
    return ts.reverse

def whitePart (b : ByteArray) (n : Nat) : Reader WhitePart := do
  let L ← line b
  let T ← templates b 4
  let count ← byte b
  let mut prev := 0
  let mut entries := []
  for _ in [:count] do
    let p ← cell b
    guard (prev ≤ cellId p)
    prev := cellId p + 1
    let x ← varint b
    let some s := decodeSym (x%8) | failure
    guard (x/8 < n)
    entries := (p, Ref.mk (x/8) s) :: entries
  return ⟨L,T,entries.reverse⟩

def node (b : ByteArray) (n : Nat) : Reader Node := do
  let tag ← byte b
  guard (1 ≤ tag ∧ tag ≤ 3)
  let bound ← byte b
  guard (1 ≤ bound ∧ bound ≤ 225)
  match tag with
  | 1 => return ⟨bound, .M (← cell b) (← whitePart b n)⟩
  | 2 => return ⟨bound, .V⟩
  | 3 => return ⟨bound, .W (← whitePart b n)⟩
  | _ => failure

def read (b : ByteArray) : Reader Certificate := do
  for expected in [71,75,80,67,1,15,0] do guard ((← byte b) = expected)
  let cap ← byte b
  guard (cap ≤ 12)
  let n ← word b
  guard (n > 0)
  let root ← word b
  guard (root < n)
  let some sym := decodeSym (← byte b) | failure
  let blacks ← points b (← byte b)
  let whites ← points b (← byte b)
  -- 每个结点至少两个字节。先检查剩余字节，以免恶意计数导致超量分配。
  guard ((← get) + 2*n ≤ b.size)
  let mut ns := Array.emptyWithCapacity n
  for _ in [:n] do ns := ns.push (← node b n)
  guard ((← get) = b.size)
  return ⟨cap,⟨root,sym⟩,blacks,whites,ns⟩
end Parse

def parse (b : ByteArray) : Option Certificate :=
  match (Parse.read b).run' 0 with
  | none => none
  | some c => if c.WF then some c else none

theorem parse_wf {b : ByteArray} {c : Certificate} (h : parse b = some c) : c.WF := by
  unfold parse at h
  split at h
  · contradiction
  · split at h
    · cases h; assumption
    · contradiction

end Gomoku.GKPC
