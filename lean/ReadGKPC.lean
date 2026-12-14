import Gomoku.Parse

open Gomoku Gomoku.GKPC

-- 只读结构回归。逐行输入文件名，输出解码后的根和结点数，不作接受判定。
def main : IO Unit := do
  let src ← IO.getStdin
  repeat
    let path := (← src.getLine).trimAscii.toString
    if path.isEmpty then break
    let data ← IO.FS.readBinFile path
    match GKPC.parse data with
    | none => IO.println "invalid"
    | some c =>
      let some u := c.nodes[c.root.id]? | throw <| IO.userError "invalid root index"
      let b := (c.blacks.map cellId).head?.getD 225
      let w := (c.whites.map cellId).head?.getD 225
      IO.println s!"parsed {c.nodes.size} {u.bound} {c.blacks.length} {b} {c.whites.length} {w} {c.cap}"
