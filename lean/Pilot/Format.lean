/-! GKPC v1.1 的严格子集。只接收 M 结点，弃权线和模板数必须是零。 -/
namespace Pilot

structure Ref where
  id : Nat
  sym : Nat

structure Node where
  bound : Nat
  move : Nat
  replies : Array (Nat × Ref)

structure Graph where
  root : Ref
  black : Array Nat
  white : Array Nat
  nodes : Array Node

namespace Parse
abbrev Reader := StateT Nat Option

def byte (b : ByteArray) : Reader Nat := do
  let i ← get
  let some x := b[i]? | failure
  set (i + 1)
  return x.toNat

def cell (b : ByteArray) : Reader Nat := do
  let x ← byte b
  guard (x < 225)
  return x

def u32 (b : ByteArray) : Reader Nat := do
  let mut x := 0
  for i in [:4] do
    x := x + ((← byte b) <<< (8 * i))
  return x

-- 最短无符号 LEB128，最多五个字节。
def ref (b : ByteArray) (count : Nat) : Reader Ref := do
  let mut v := 0
  for i in [:5] do
    let z ← byte b
    v := v + ((z % 128) <<< (7 * i))
    if z < 128 then
      guard (i = 0 ∨ z ≠ 0)
      guard (v < 2^32 ∧ v / 8 < count)
      return ⟨v / 8, v % 8⟩
  failure

def stones (b : ByteArray) : Reader (Array Nat) := do
  let n ← byte b
  let mut pts := #[]
  for _ in [:n] do pts := pts.push (← cell b)
  return pts

def node (b : ByteArray) (count : Nat) : Reader Node := do
  guard ((← byte b) = 1)
  let bound ← byte b
  guard (1 ≤ bound ∧ bound ≤ 225)
  let move ← cell b
  guard ((← byte b) = 0)
  guard ((← byte b) = 0)
  let n ← byte b
  let mut prev := 0
  let mut xs := #[]
  for _ in [:n] do
    let w ← cell b
    guard (prev ≤ w)
    prev := w + 1
    xs := xs.push (w, ← ref b count)
  return ⟨bound, move, xs⟩

def graph (b : ByteArray) : Reader Graph := do
  for x in [71,75,80,67,1,15,0] do guard ((← byte b) = x)
  guard ((← byte b) ≤ 12)
  let n ← u32 b
  let root ← u32 b
  let sym ← byte b
  guard (0 < n ∧ root < n ∧ sym < 8)
  let blacks ← stones b
  let whites ← stones b
  guard ((← get) + 6*n ≤ b.size)
  let mut ns := #[]
  for _ in [:n] do ns := ns.push (← node b n)
  guard ((← get) = b.size)
  return ⟨⟨root, sym⟩, blacks, whites, ns⟩
end Parse

def parse (b : ByteArray) : Option Graph := (Parse.graph b).run' 0

end Pilot
