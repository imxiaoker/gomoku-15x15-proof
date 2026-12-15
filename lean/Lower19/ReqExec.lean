import LowerCore.Derive

/-! §6.2、§6.4。从经过原点的窗开始，按平移归约要求。固定黑着后，
支撑与白点以该黑着为原点，直到输出父行才重新选择原点。 -/
namespace LB
namespace ReqBuild

def dirs : PS := [(1,0), (0,1), (1,1), (1,-1)]

def centeredWindow (d : Pt) (i : Nat) : PS :=
  (List.range 5).map fun j =>
    ((Int.ofNat j - Int.ofNat i) * d.1, (Int.ofNat j - Int.ofNat i) * d.2)

def windows : List PS :=
  dirs.flatMap fun d => (List.range 5).map (centeredWindow d)

-- 原始终端表只去掉完全相同的项，尚不作蕴含删减。
def addTerminal (t : ReqTable) (a h : PS) : ReqTable :=
  let u := norm a
  let v := untr h (anchor a)
  let hs := t.getD u []
  if hs.contains v then t else t.insert u (v :: hs)

def addPairs (t : ReqTable) (l r : PS) : ReqTable :=
  l.foldl (fun s b =>
    r.foldl (fun s c =>
      if b == O || c == O || b == c || l.contains c || r.contains b then s
      else
        let h := sortPts [O, b, c]
        addTerminal s (diff (union l r) h) h) s) t

end ReqBuild
open ReqBuild

def terminalRaw : ReqTable :=
  let fours := windows.foldl (fun t l => addTerminal t (diff l [O]) [O]) {}
  windows.foldl (fun t l => windows.foldl (fun s r => addPairs s l r) t) fours


end LB
