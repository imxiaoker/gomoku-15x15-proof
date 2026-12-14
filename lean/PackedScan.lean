import Pilot.Checker

/-! 测时专用的单色位运算。每行后面留四个无效位，使用自然数承载掩码。
    仅与窗口枚举逐份比对，未接入核对器，也不作为任何定理的依据。 -/
namespace PackedScan

def bit (p : Nat) : Nat := 1 <<< (19*(p/15) + p%15)

def pack (a : ByteArray) : Nat × Nat := Id.run do
  let mut own := 0
  let mut free := 0
  for p in [:225] do
    if a[p]! == 1 then own := own ||| bit p
    if a[p]! == 0 then free := free ||| bit p
  return (own, free)

-- 显式枚举。使用与规则文件一致的 572 个窗口。
def byWindows (a : ByteArray) : Nat × Nat := Id.run do
  let mut fp := 0
  let mut f4 := 0
  for line in Pilot.segments do
    let mut count := 0
    let mut first := 225
    let mut second := 225
    let mut blocked := false
    for p in line do
      match a[p]! with
      | 0 => second := first; first := p
      | 1 => count := count + 1
      | _ => blocked := true
    unless blocked do
      if count == 4 then fp := fp ||| bit first
      if count == 3 then f4 := f4 ||| bit first ||| bit second
  return (fp, f4)

private def spread (x s : Nat) : Nat :=
  let y := x ||| (x <<< s)
  y ||| (y <<< (2*s)) ||| (x <<< (4*s))

-- 对每个候选窗口起点，同时维护恰有 0、1、2 个空点且没有对方子的前缀。
def scan (own free : Nat) : Nat × Nat := Id.run do
  let mut fp := 0
  let mut f4 := 0
  for step in [1, 19, 20, 18] do
    let mut complete := own
    let mut one := free
    let mut two := 0
    for i in [1, 2, 3, 4] do
      let x := own >>> (i*step)
      let e := free >>> (i*step)
      two := (two &&& x) ||| (one &&& e)
      one := (one &&& x) ||| (complete &&& e)
      complete := complete &&& x
    fp := fp ||| spread one step
    f4 := f4 ||| spread two step
  return (fp &&& free, f4 &&& free)

def boards (data : ByteArray) : Array (Nat × Nat) := Id.run do
  let mut result := #[]
  for i in [:data.size / 225] do
    result := result.push (pack (data.extract (225*i) (225*(i+1))))
  return result

def crosscheck (data : ByteArray) : IO Unit := do
  for i in [:data.size / 225] do
    let a := data.extract (225*i) (225*(i+1))
    let (own, free) := pack a
    unless scan own free == byWindows a do throw <| IO.userError s!"mask mismatch at {i}"

def scanAll (samples : Array (Nat × Nat)) : Nat := Id.run do
  let mut acc := 0
  for (own, free) in samples do
    let (fp, f4) := scan own free
    acc := acc ^^^ fp ^^^ (f4 <<< 1)
  return acc

end PackedScan
