import LowerCore.RecordExec

/-! 只读诊断。反查已留下的记录和由它们生成的链接，只求值空白局面。
此项不检查筛掉的候选，也不声称遍历了任意白集。 -/
namespace LB.Diag
open EV

private def hasSupport (ix : Index) (k : PS) : Bool :=
  match ix with
  | .top t => t.contains k
  | .prev t => t.contains k

-- 每个子集只查一次完整键，不在线性支撑表中逐项搜索。
private def recoverUnion (ix : Index) (t : PS) : PS :=
  sortPts ((parts t).filter fun a => !a.isEmpty && hasSupport ix (norm a)).flatten

-- 重建 D(U)，先保留每行的所有依赖点，再按需要扣除已占黑点。
private def fullDomain (ix : Index) (u : PS) : PS :=
  let all := (parts u).flatMap fun a =>
    if a.isEmpty then [] else
    let key := norm a
    let z := anchor a
    match ix with
    | .top t => (t.getD key []).flatMap (fun h => tr h z)
    | .prev t => (t.getD key []).flatMap fun e =>
        plus e.gap z :: tr e.child.scope (plus e.offset z)
  sortPts all

-- 完整键包括父支撑、删去点、子记录到父坐标的位移和子记录的原始黑集。
private abbrev LinkKey := PS × Pt × Pt × PS

private def expectedKey (t : PS) (p : Pt) : LinkKey :=
  let a := diff t [p]
  let z := anchor a
  (untr a z, minus p z, minus O z, t)

-- 在记录右侧补足与删点无关的黑子，另留一个可作为黑着的新点。
private def verifyWitnesses (j : Nat) (a : PS) (e : Link Node) : IO Bool := do
  let t := tr e.child.black e.offset
  let p := e.gap
  unless !a.contains p && sortPts (p :: a) == t do
    throw <| IO.userError s!"W{j} reverse placement: support={a} gap={p} record={t}"
  let right := t.foldl (fun m q => max m q.1) (0 : Int)
  let extra := (List.range (j - t.length)).map fun i => (right + 2 + Int.ofNat i, (0 : Int))
  let fresh : Pt := (right + 1, 0)
  let openX := union a extra
  unless openX.length + 1 == j && sub a openX && !openX.contains p &&
      sub t (p :: openX) do
    throw <| IO.userError s!"W{j} reverse open: support={a} gap={p} X={openX}"
  -- 满长记录在恰 j-1 黑时不可能已全黑，此时仅检查集合包含关系。
  let blockedX := union t (extra.take (j - 1 - t.length))
  let fits := t.length < j
  unless (!fits || blockedX.length + 1 == j) && sub a blockedX &&
      blockedX.contains p && sub t blockedX && !blockedX.contains fresh &&
      sub t (fresh :: blockedX) do
    throw <| IO.userError s!"W{j} reverse occupied: support={a} gap={p} X={blockedX} new={fresh}"
  return fits

def reviewRecords (ix : Index) (d j : Nat) (rs : Records) : IO Unit := do
  let mut cache : Cache := default
  let mut scopes : Std.HashMap PS PS := ∅
  let mut expected : Std.HashSet LinkKey := ∅
  let mut extraRecords := 0
  for n in rs do
    let t := n.black
    unless recOK j n && !scopes.contains t do
      throw <| IO.userError s!"W{j} reverse invalid or duplicate record: T={t}"
    let u := recoverUnion ix t
    let ds := fullDomain ix u
    let extra := diff t u
    unless !u.isEmpty && sub u t && sub extra (diff ds u) && diff ds t == n.scope do
      throw <| IO.userError s!"W{j} reverse localization: T={t} U={u} E={extra}"
    if !extra.isEmpty then extraRecords := extraRecords + 1
    let (bad, next) := eval d n [] cache
    unless bad do throw <| IO.userError s!"W{j} reverse F(T,empty) != 1: T={t}"
    cache := next
    scopes := scopes.insert t n.scope
    for p in t do
      let key := expectedKey t p
      if expected.contains key then
        throw <| IO.userError s!"W{j} reverse duplicate deletion: key={key}"
      expected := expected.insert key
  let .prev table := parentIndex rs
    | throw <| IO.userError s!"W{j} reverse parent index kind"
  let total := expected.size
  let mut occupied := 0
  for (a, es) in table.toList do
    unless !es.isEmpty && !a.isEmpty && anchor a == O && sortPts a == a do
      throw <| IO.userError s!"W{j} reverse parent bucket: support={a}"
    for e in es do
      let key := (a, e.gap, e.offset, e.child.black)
      unless expected.contains key && scopes[e.child.black]? == some e.child.scope do
        throw <| IO.userError s!"W{j} reverse unexpected or repeated link: key={key}"
      expected := expected.erase key
      if ← verifyWitnesses j a e then occupied := occupied + 1
  if let key :: _ := expected.toList then
    throw <| IO.userError s!"W{j} reverse missing link: key={key}"
  IO.println s!"W{j} reverse W=empty records={rs.length} nonemptyE={extraRecords} open={total} occupied={occupied} occupiedGeometryOnly={total-occupied} leaves={cache.leaves} cache={cache.size}"
  (← IO.getStdout).flush

end LB.Diag
