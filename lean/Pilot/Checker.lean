import Gomoku.Windows
import Pilot.Format

/-! 仅供第一阶段实测。返回 true 表示通过这个 M/显式/IMM 子集核对器。
    本模块尚无将返回值提升成 BW 的可靠性定理。 -/
namespace Pilot

-- 每格一字节，空、黑、白依次为 0、1、2。窗口从规格导出。
def segments : Array (Array Nat) :=
  (Gomoku.windows.map fun w => ((List.finRange 5).map fun i =>
    let p := w.cell i
    15*p.1.val + p.2.val).toArray).toArray

structure Features where
  blackWin : Bool := false
  whiteWin : Bool := false
  blackPoints : List Nat := []
  whiteThreat : Bool := false

-- 黑成五点允许重复。IMM 用存在性而非列表长度判断。
def features (a : ByteArray) : Features := Id.run do
  let mut out : Features := {}
  for line in segments do
    let mut b := 0
    let mut w := 0
    let mut hole := 225
    for p in line do
      match a[p]?.getD 0 with
      | 1 => b := b + 1
      | 2 => w := w + 1
      | _ => hole := p
    if b == 5 then out := { out with blackWin := true }
    if w == 5 then out := { out with whiteWin := true }
    if b == 4 && hole < 225 then out := { out with blackPoints := hole :: out.blackPoints }
    if w == 4 && hole < 225 then out := { out with whiteThreat := true }
  return out

-- GKPC §2。子坐标 x 处的值等于父坐标 σ(x) 处的值。
def image (s i : Nat) : Nat :=
  let r := i / 15
  let c := i % 15
  match s with
  | 1 => 15*c + (14-r)
  | 2 => 15*(14-r) + (14-c)
  | 3 => 15*(14-c) + r
  | 4 => 15*r + (14-c)
  | 5 => 15*(14-r) + c
  | 6 => 15*c + r
  | 7 => 15*(14-c) + (14-r)
  | _ => i

def localBoard (s : Nat) (a : ByteArray) : ByteArray := Id.run do
  if s == 0 then return a
  let mut result := ByteArray.emptyWithCapacity 225
  for i in [:225] do result := result.push (a[image s i]?.getD 0)
  return result

def rootBoard (g : Graph) : Option ByteArray := do
  -- 这里只有轮黑的 M 结点，每条边随后恰好各加一枚黑白子。
  guard (g.black.size = g.white.size)
  let mut a := ByteArray.mk (Array.replicate 225 0)
  for p in g.black do
    guard (a[p]? == some 0)
    a := a.set! p 1
  for p in g.white do
    guard (a[p]? == some 0)
    a := a.set! p 2
  let info := features a
  guard (!info.blackWin && !info.whiteWin)
  return a

abbrev Seen := Array (Option ByteArray)

-- §4.2。燃料只保证结构递归。另在每条引用上检查实际预算和逐格相等。
def visit (g : Graph) : Nat → Ref → ByteArray → Nat → Seen → Option Seen
  | 0, _, _, _, _ => none
  | fuel+1, r, actual, budget, seen => do
    let n ← g.nodes[r.id]?
    let X := localBoard r.sym actual
    let prior ← seen[r.id]?
    guard (n.bound ≤ budget)
    if let some old := prior then
      guard (old == X)
      return seen
    let mut seen := seen.setIfInBounds r.id (some X)
    guard (X[n.move]? == some 0)
    let Y := X.set! n.move 1
    let info := features Y
    if info.blackWin then
      guard n.replies.isEmpty
      return seen
    -- 白方至少走一手，黑方还须走制胜手。在减二之前先检查界。
    guard (3 ≤ n.bound)
    guard (!info.whiteThreat && Y.data.any (· == 0))
    let mut j := 0
    for w in [:225] do
      if let some (p, child) := n.replies[j]? then
        if p == w then
          guard (Y[w]? == some 0)
          seen ← visit g fuel child (Y.set! w 2) (n.bound - 2) seen
          j := j + 1
          continue
      if Y[w]? == some 0 then
        guard (info.blackPoints.any (· != w))
    guard (j = n.replies.size)
    return seen

def checkGraph (g : Graph) : Option Unit := do
  let X ← rootBoard g
  let seen ← visit g 225 g.root X 225 (Array.replicate g.nodes.size none)
  guard (seen.all Option.isSome)

def check (b : ByteArray) : Bool := ((parse b).bind checkGraph).isSome

end Pilot
