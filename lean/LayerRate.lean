import Gomoku.Packed
import PackedScan

open Gomoku Gomoku.Color Gomoku.GKPC

-- 每个样本做一次合法黑着。先用独立逐窗口法比对新棋形，再测增量更新和三个投影。
def loadSample (data : ByteArray) (i : Nat) : Packed × Cell := Id.run do
  let x := pack fun p =>
    match data[225*i + cellId p]!.toNat with
    | 1 => some black
    | 2 => some white
    | _ => none
  let p := atId (i % 225)
  return (x, if has x.free p then p else pick x.free)

def remap (m : Nat) : Nat :=
  (points m).foldl (fun a p => a ||| PackedScan.bit (cellId p)) 0

def validate (data : ByteArray) (i : Nat) (x : Packed) (p : Cell) : IO Unit := do
  let y := x.add black p
  let a := (data.extract (225*i) (225*(i+1))).set! (cellId p) 1
  let (f,t) := PackedScan.byWindows a
  unless remap (y.fp black) == f && remap (y.four black) == t do
    throw <| IO.userError s!"incremental mismatch in sample {i}"
  let b := a.data.map fun v => if v == 0 then 0 else 3-v
  let (g,u) := PackedScan.byWindows ⟨b⟩
  unless remap (y.fp white) == g && remap (y.four white) == u do
    throw <| IO.userError s!"blocking mismatch in sample {i}"

def runOnce (samples : Array (Packed × Cell)) (salt : Nat) : Nat := Id.run do
  let mut total := salt
  for (pos,p) in samples do
    let y := pos.add black p
    total := total ^^^ y.fp black ^^^ y.fp white ^^^ y.four black
  return total

def main (args : List String) : IO Unit := do
  for f in args do
    let data ← IO.FS.readBinFile f
    unless data.size % 225 == 0 do throw <| IO.userError "bad sample length"
    let mut samples := #[]
    for i in [:data.size / 225] do
      let (x, p) := loadSample data i
      validate data i x p
      samples := samples.push (x,p)
    for i in [:6] do
      let start ← IO.monoNanosNow
      let score := runOnce samples i
      let dt := (← IO.monoNanosNow) - start
      IO.println s!"{samples.size} {score ^^^ i} {dt}"
