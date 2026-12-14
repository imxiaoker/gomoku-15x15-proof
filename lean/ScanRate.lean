import Pilot.Checker
import PackedScan

/-! 独立的原生微基准。输入为抽样的 225 字节棋形，不产生证明。 -/

private def sample (data : ByteArray) (i : Nat) : ByteArray :=
  data.extract (225*i) (225*(i+1))

private def scanAll (data : ByteArray) : Nat := Id.run do
  let mut n := 0
  for i in [:data.size / 225] do
    let info := Pilot.features (sample data i)
    n := n + info.blackPoints.length + info.whiteThreat.toNat +
      info.whiteWin.toNat + info.blackWin.toNat
  return n

-- 按实际登记表的数据结构物化 n 份独立棋形。只估计表的分量。
private def table (data : ByteArray) (n : Nat) : Pilot.Seen := Id.run do
  let mut a : Pilot.Seen := Array.emptyWithCapacity n
  for i in [:n] do
    a := a.push (some (sample data (i % (data.size / 225))))
  return a

-- Linux 给出本进程用户态和内核态累计时钟滴答。其他平台只记录墙钟。
private def ticks : IO Nat := do
  try
    let fields := ((← IO.FS.readFile "/proc/self/stat").splitOn ") ").getLast?.getD ""
    let cols := fields.splitOn " "
    return ((cols[11]?.getD "").toNat?.getD 0) + ((cols[12]?.getD "").toNat?.getD 0)
  catch _ => return 0

def main (args : List String) : IO Unit := do
  let [path, arg] := args | throw <| IO.userError "expected sample path and table size"
  let some count := (if arg == "bits" then some 0 else arg.toNat?) | throw <| IO.userError "invalid table size"
  let data ← IO.FS.readBinFile path
  unless data.size > 0 && data.size % 225 == 0 do throw <| IO.userError "bad sample"
  if arg == "bits" then
    PackedScan.crosscheck data
    for _ in [:6] do
      let frames ← IO.FS.readBinFile path
      let masks := PackedScan.boards frames
      let cpu ← ticks
      let t ← IO.monoNanosNow
      let score := PackedScan.scanAll masks
      let dt := (← IO.monoNanosNow) - t
      let used := (← ticks) - cpu
      IO.println s!"sample {masks.size} {score} {dt} {used}"
  else if count > 0 then
    let seen := table data count
    let total := seen.foldl (fun n b => n + (b.map ByteArray.size).getD 0) 0
    IO.println s!"bytes {total}"
  else
    -- 前一轮只作预热。每轮重新读入，计时排除文件读取。
    for _ in [:6] do
      let frames ← IO.FS.readBinFile path
      let cpu ← ticks
      let t ← IO.monoNanosNow
      let score := scanAll frames
      let dt := (← IO.monoNanosNow) - t
      let used := (← ticks) - cpu
      IO.println s!"sample {frames.size / 225} {score} {dt} {used}"
