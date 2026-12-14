import Pilot.Checker

-- 从标准输入读取路径，每个文件只输出解析和核对结果。
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let name := (← input.getLine).trimAscii.toString
    if name.isEmpty then break
    let data ← IO.FS.readBinFile name
    let graph := Pilot.parse data
    IO.println s!"{graph.isSome} {(graph.bind Pilot.checkGraph).isSome}"
