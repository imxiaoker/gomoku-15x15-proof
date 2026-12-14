import Gomoku.Checker

open Gomoku Gomoku.GKPC

-- 标准输入逐行给文件。单类模式额外要求白子编号与解码出的根一致。
def main (args : List String) : IO Unit := do
  match args with
  | [raw, path] =>
    let some w := raw.toNat?.bind decodeCell | throw (IO.userError "invalid cell")
    let bytes ← IO.FS.readBinFile path
    IO.println (verifiedCheck w bytes)
  | [] =>
    let src ← IO.getStdin
    repeat
      let path := (← src.getLine).trimAscii.toString
      if path.isEmpty then break
      let bytes ← IO.FS.readBinFile path
      IO.println (check bytes)
  | _ => throw (IO.userError "expected optional cell-id and path")
