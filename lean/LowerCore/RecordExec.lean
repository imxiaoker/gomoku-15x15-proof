import LowerCore.EvalExec
import LowerCore.Unions

namespace LB
open EV

def validFamily (t : ReqTable) (m : Nat) : Bool :=
  t.toList.all fun (a, hs) =>
    2 ≤ a.length && a.length ≤ m && sortPts a == a && anchor a == O &&
    hs.all fun h => (inter a h).isEmpty && h.eraseDups == h

/-- 最高层到第 2 层共用同一个扩张函数。域中每一点只取一次。 -/
def extras (u : PS) (k : Nat) (ds : PS) (out : Keys) : Keys :=
  match ds with
  | [] => out.insert (norm (sortPts u))
  | y :: ys =>
    match k with
    | 0 => out.insert (norm (sortPts u))
    | k+1 => extras (y :: u) k ys (extras u (k+1) ys out)

def extend (ix : Index) (j : Nat) (out : Keys) (u : PS) : Keys :=
  if u.length == j then out.insert u
  else extras u (j-u.length) (makeNode ix u).scope out

def candidates (ix : Index) (j : Nat) : Keys :=
  (glued false j (supports ix)).foldl (fun ks us => us.fold (extend ix j) ks) {}

def shapeOK (j : Nat) (a : PS) : Bool :=
  j < 2*a.length && a.length ≤ j && sortPts a == a && anchor a == O

def indexOK (ix : Index) (j : Nat) : Bool :=
  (supports ix).all (shapeOK j)

structure Layer where
  records : Records
  cache : Cache

def screen (ix : Index) (depth : Nat) (acc : Layer) (x : PS) : Layer :=
  let n := makeNode ix x
  let (bad, c) := eval depth n [] acc.cache
  ⟨if bad then n :: acc.records else acc.records, c⟩

def classify (ix : Index) (depth : Nat) (ks : Keys) : Layer :=
  ks.toList.foldl (screen ix depth) ⟨[], default⟩

def recOK (j : Nat) (n : Node) : Bool :=
  2 ≤ n.black.length && n.black.length ≤ j && sortPts n.black == n.black && anchor n.black == O

end LB
