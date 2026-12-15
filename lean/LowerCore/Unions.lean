import LowerCore.Basic

namespace LB

/-- 固定根时保持坐标，局部化时用交集的最小点对齐。 -/
def basePt (rooted : Bool) (a : PS) : Pt := if rooted then O else anchor a

def rel (rooted : Bool) (a : PS) : PS := if rooted then a else norm a

abbrev Extensions := Std.HashMap PS (List PS)

def extendKey (rooted : Bool) (cap : Nat) (b : PS) (ix : Extensions) (a : PS) : Extensions :=
  if (rooted || !a.isEmpty) && a.length < b.length && 2*b.length ≤ cap + a.length then
    let k := rel rooted a
    let z := untr (diff b a) (basePt rooted a)
    ix.insert k (z :: ix.getD k [])
  else ix

def addBlocks (rooted : Bool) (cap : Nat) (ix : Extensions) (b : PS) : Extensions :=
  if b.length < cap then (parts b).foldl (extendKey rooted cap b) ix else ix

def addUnion (sets : Array Keys) (u : PS) : Array Keys :=
  sets.modify u.length (fun s => s.insert u)

def mergeBlock (rooted : Bool) (cap : Nat) (u a : PS) (sets : Array Keys) (z : PS) :
    Array Keys :=
  if z.length + a.length ≤ u.length && z.length + u.length ≤ cap then
    let v := union u (tr z (basePt rooted a))
    if v.length == z.length + u.length then addUnion sets (rel rooted v) else sets
  else sets

def glueOne (rooted : Bool) (cap : Nat) (ix : Extensions) (sets : Array Keys) (u : PS) :
    Array Keys :=
  (parts u).foldl (fun acc a =>
    (ix.getD (rel rooted a) []).foldl (mergeBlock rooted cap u a) acc) sets

def glueSize (rooted : Bool) (cap : Nat) (ix : Extensions) (sets : Array Keys) (k : Nat) :
    Array Keys :=
  (sets[k]?.getD {}).toList.foldl (glueOne rooted cap ix) sets

def glued (rooted : Bool) (cap : Nat) (supports : List PS) : Array Keys :=
  let levels := supports.foldl addUnion (Array.replicate (cap+1) {})
  let ix := supports.foldl (addBlocks rooted cap) {}
  (List.range cap).foldl (glueSize rooted cap ix) levels

end LB
