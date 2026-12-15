import LowerCore.Basic

/-! 要求族的附加诊断。逐项检查输出的反链性质和原始来源。
从子行直接建立按删根后支撑索引的表，不调用标记递归或投影极小化。 -/
namespace LB.Diag

private abbrev Sources := Std.HashMap PS (List (Pt × List PS))
private abbrev AtRoot := Std.HashMap Pt (List PS)

private def increasing (s : PS) : Bool := Id.run do
  let p :: rest := s | return true
  let mut last := p
  for q in rest do
    unless beforePt last q do return false
    last := q
  return true

private def shape (label : String) (t : ReqTable) (cap : Nat) : Except String Unit := do
  for (a,hs) in t do
    unless 2 ≤ a.length && a.length ≤ cap && anchor a == O && increasing a && !hs.isEmpty do
      throw s!"{label} invalid support A={a}"
    for h in hs do
      unless increasing h && !(a.any h.contains) do
        throw s!"{label} invalid row A={a} h={h}"

-- 子支撑 A 中的每一点都可作根。以 B=A∖{p} 的首点为相对坐标原点，
-- 同一平移用于标签 p 和全部白集。不同标签和不同白集不作删减。
private def sourceIndex (t : ReqTable) : Sources :=
  t.fold (fun idx a hs =>
    a.foldl (fun acc p =>
      let b := diff a [p]
      let z := anchor b
      let key := untr b z
      let group := (minus p z, hs.map (fun h => untr h z))
      acc.insert key (group :: acc.getD key [])) idx) {}

-- 同一输出支撑只取一次幂集。未命中的 B 不参与，命中的每条投影供
-- 同一支撑的所有输出行复用。这里的 p 和 h 都已恢复到 a 的坐标。
private def atSupport (idx : Sources) (a : PS) (bs : List PS) : AtRoot := Id.run do
  let mut groups : AtRoot := {}
  for b in bs do
    if b.isEmpty then continue
    let z := anchor b
    for (q,hs) in idx.getD (untr b z) [] do
      let p := plus q z
      if a.contains p then continue
      let mut projected := groups.getD p []
      for h in hs do
        projected := diff (tr h z) a :: projected
      groups := groups.insert p projected
  return groups

-- 每个候选根 p∈h 下，取所有 hᵢ∖a ⊆ h 的子行。它们非空，且在 a 外无
-- 公共点时，实际并 U ⊆ a 且 I ⊆ a，故 Z ⊆ a。白条件扣去 a 后也包含于 h。
-- 交一旦为空就可以停止，已取子族本身就是见证。
private def derived (groups : AtRoot) (h : PS) : Bool := Id.run do
  for p in h do
    let mut common : Option PS := none
    for w in groups.getD p [] do
      if sub w h then
        let next := match common with
          | none => w
          | some prev => inter prev w
        if next.isEmpty then return true
        common := some next
  return false

private def comparable : List PS → Option (PS × PS)
  | [] => none
  | h :: hs =>
    match hs.find? (fun g => if g.length ≤ h.length then sub g h else sub h g) with
    | some g => some (h,g)
    | none => comparable hs

private def checkRows (t out : ReqTable) (m : Nat) (terminal : Bool) :
    Except String (Nat × Nat) := do
  shape "source" t (if terminal then m else m+1)
  shape "output" out m
  let idx : Sources := if terminal then {} else sourceIndex t
  let mut original := 0
  let mut generated := 0
  for (a,hs) in out do
    if let some (h,g) := comparable hs then
      throw s!"same-support implication A={a} h={h} g={g}"
    let bs := parts a
    for b in bs do
      if b.isEmpty || b.length == a.length then continue
      for g in out.getD (norm b) [] do
        let moved := tr g (anchor b)
        let excess := diff moved a
        if let some h := hs.find? (sub excess) then
          throw s!"strict-support implication A={a} h={h} B={b} g={moved}"
    let inherited := t.getD a []
    let groups : AtRoot := if terminal then {} else atSupport idx a bs
    for h in hs do
      if inherited.contains h then
        original := original + 1
      else if terminal then
        throw s!"missing terminal source A={a} h={h}"
      else if derived groups h then
        generated := generated + 1
      else
        throw s!"missing backward source A={a} h={h}"
  return (original,generated)

/-- terminal 表示本次只检查终端表的删减。其余调用同时检查继承和倒推来源。 -/
def reviewReq (t out : ReqTable) (m : Nat) (terminal : Bool) : IO Unit := do
  match checkRows t out m terminal with
  | .error message => throw <| IO.userError s!"R{m} {message}"
  | .ok (original,generated) =>
    IO.println s!"R{m} antichain OK, original={original}, derived={generated}, total={original+generated}"
    (← IO.getStdout).flush

end LB.Diag
