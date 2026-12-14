import Lean.Elab.Tactic.Decide
import Lean.Elab.BuiltinTerm
import Lean.Elab.Tactic.Basic

namespace Bench

-- 每个字节映成 U+0001 到 U+0100。字符串不含 NUL，且无需构造逐字节语法树。
def pack (b : ByteArray) : String :=
  b.foldl (fun s x => s.push (Char.ofNat (x.toNat + 1))) ""

def unpack (s : String) : ByteArray :=
  s.foldl (fun a ch => a.push (ch.toNat - 1).toUInt8)
    (ByteArray.emptyWithCapacity s.utf8ByteSize)

-- 另一条路径接收无换行的小写十六进制文本，非法编码返回空数组。
private def digit (x : UInt8) : UInt8 :=
  if 48 ≤ x && x ≤ 57 then x - 48
  else if 97 ≤ x && x ≤ 102 then x - 87
  else 255

def unhex (s : String) : ByteArray := Id.run do
  let b := s.toUTF8
  if b.size % 2 != 0 then return .empty
  let mut a := ByteArray.emptyWithCapacity (b.size / 2)
  for i in [:b.size / 2] do
    let x := digit b[2*i]!
    let y := digit b[2*i+1]!
    if x > 15 || y > 15 then return .empty
    a := a.push (16*x + y)
  return a

-- 非密码学指纹，强制读取每个字节。基准程序另行执行 SHA-256 和逐字节比较。
def fingerprint (b : ByteArray) : UInt64 :=
  b.foldl (fun h x => (h ^^^ x.toUInt64) * 1099511628211) 14695981039346656037

open Lean Elab

elab "gkpc% " file:str : term => do
  let some dir := (System.FilePath.mk (← getFileName)).parent
    | throwError "missing source directory"
  let data ← IO.FS.readBinFile (dir / file.getString)
  return mkApp (mkConst ``unpack) (mkStrLit (pack data))

-- 试点数据仅作运行测试。失败使构建报错，不生成计算定理。
def timedCheck (tag : String) (test : Unit → Bool) : IO Unit := do
  let start ← IO.monoNanosNow
  unless test () do throw (IO.userError s!"test failed {tag}")
  let dt := (← IO.monoNanosNow) - start
  IO.println s!"EVAL {tag} {dt} ns"

end Bench
