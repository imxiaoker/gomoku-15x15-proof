import LowerCore.Unions

namespace LB
namespace ReqBuild

-- 较小支撑 b 的白条件 g 先还原到 a 的坐标，再扣掉 a，才可判断蕴含。
def trim (done : ReqTable) (a : PS) (hs : List PS) : List PS :=
  (parts a).foldl (fun remaining b =>
    if b.isEmpty || b.length >= a.length || remaining.isEmpty then remaining
    else
      (done.getD (norm b) []).foldl (fun rs g =>
        let d := diff (tr g (anchor b)) a
        rs.filter (fun h => !sub d h)) remaining) hs

def reduceBucket (done : ReqTable) (a : PS) (hs : List PS) : ReqTable :=
  let keep := (trim done a hs).foldl putMin []
  if keep.isEmpty then done else done.insert a (keep ++ done.getD a [])

end ReqBuild
open ReqBuild

-- 按支撑大小递增，只用已保留的小支撑删去较大支撑的行。
def reduceReq (t : ReqTable) (cap : Nat) : ReqTable :=
  (List.range (cap+1)).foldl (fun done n =>
    t.fold (fun s a hs =>
      if a.length == n then reduceBucket s a hs else s) done) {}

namespace ReqBuild

def rootAt (d : ReqTable) (a : PS) (hs : List PS) (p : Pt) : ReqTable :=
  let b := untr (diff a [p]) p
  d.insert b (hs.map (fun h => untr h p) ++ d.getD b [])

def roots (t : ReqTable) (m : Nat) : ReqTable :=
  t.fold (fun d a hs =>
    if 2 <= a.length && a.length <= m+1 then
      a.foldl (fun s p => rootAt s a hs p) d
    else d) {}

-- 取所有 B ⊆ U 的根行。此处可以极小化，不能将同样的删减用于局部化的 D(U)。
def projected (d : ReqTable) (u : PS) : List PS :=
  (parts u).foldl (fun f b =>
    (d.getD b []).foldl (fun fs h => putMin fs (diff h u)) f) []

abbrev Leaves := List (PS × PS)

-- 固定一个并 U。todo 是首个 F 中尚未检查的点，j 为当前交，k 是已标记点。
-- 新集合只能缩小交，已从交中消失的点可跳过，两种分支都递归于 todo 的尾部。
-- 只用已完成叶剪枝，即使后续还会扩大 k，已有叶仍蕴含该分支的每个输出。
def visit (f : List PS) (room : Nat) (todo j k v : PS) (seen : Leaves) : Leaves :=
  match todo with
  | [] => (k,v) :: seen
  | x :: xs =>
    if !j.contains x then visit f room xs j k v seen
    else if seen.any (fun leaf => leaf.1 == k && sub leaf.2 v) then seen
    else
      let marked :=
        if k.length < room then visit f room xs j (k ++ [x]) v seen else seen
      f.foldl (fun acc h =>
        if !h.contains x && sub k h then
          visit f room xs (inter j h) k (union v h) acc
        else acc) marked

def derive (f : List PS) (room : Nat) : Leaves :=
  match f with
  | [] => []
  | first :: rest =>
    if (rest.foldl inter first).length > room then []
    else
      let fs := f.mergeSort (fun a b => a.length <= b.length)
      fs.foldl (fun seen h => visit fs room h h [] h seen) []

def emitLeaf (t : ReqTable) (u : PS) (leaf : PS × PS) : ReqTable :=
  let a := union u leaf.1
  let h := union [O] (diff leaf.2 leaf.1)
  let key := norm a
  t.insert key (putMin (t.getD key []) (untr h (anchor a)))

def emitAt (d : ReqTable) (m : Nat) (t : ReqTable) (u : PS) : ReqTable :=
  (derive (projected d u) (m - u.length)).foldl (fun s l => emitLeaf s u l) t

def rawStep (t : ReqTable) (m : Nat) : ReqTable :=
  let d := roots t m
  let groups := glued true m d.keys
  let inherited := t.filter (fun a _ => a.length <= m)
  groups.foldl (fun s us => us.fold (emitAt d m) s) inherited

end ReqBuild

def stepReq (t : ReqTable) (m : Nat) : ReqTable :=
  reduceReq (rawStep t m) m

end LB
