import Lower19.Check19
import Lower19.DiagOpen

open LB LB.EV

def say (start : Nat) (s : String) : IO Unit := do
  IO.println s!"{(← IO.monoMsNow) - start} ms  {s}"
  (← IO.getStdout).flush

def requireEq (key : String) (got want : Nat) : IO Unit :=
  unless got == want do
    throw <| IO.userError s!"{key}: expected {want}, got {got}"

def auditReq (start : Nat) (key : String) (t : ReqTable) (rows : Nat) (n : Option Nat) :
    IO Unit := do
  let count := t.fold (fun a _ hs => a + hs.length) 0
  say start s!"{key} rows={count} supports={t.size}"
  requireEq (key ++ ".rows") count rows
  if let some k := n then requireEq (key ++ ".supports") t.size k

def auditFamilies (start : Nat) : IO ReqTable := do
  let raw := terminalRaw
  auditReq start "raw" raw 2620 none
  unless validFamily raw 7 do throw <| IO.userError "invalid raw"
  let r7 := reduceReq raw 7
  auditReq start "R7" r7 2460 (some 1588)
  unless validFamily r7 7 do throw <| IO.userError "invalid R7"
  let r6 := stepReq r7 6
  auditReq start "R6" r6 60156 (some 28666)
  unless validFamily r6 6 do throw <| IO.userError "invalid R6"
  let r5 := stepReq r6 5
  auditReq start "R5" r5 815736 (some 107149)
  unless validFamily r5 5 do throw <| IO.userError "invalid R5"
  return r5

def auditLevel (start : Nat) (j : Nat) (ix : Index)
    (least sets small total : Nat) : IO Records := do
  let key := s!"W{j}"
  let s := (supports ix).foldl (fun t a => min t a.length) (j+1)
  requireEq (key ++ ".s") s least
  unless indexOK ix j do throw <| IO.userError (key ++ " index")
  let ks := candidates ix j
  say start s!"{key} s={s} tested={ks.size}"
  requireEq (key ++ ".tested") ks.size sets
  let r := classify ix (5-j) ks
  let n := (r.records.filter (fun v => v.black.length < j)).length
  say start s!"{key} records={r.records.length} short={n} leaves={r.cache.leaves} cache={r.cache.size}"
  requireEq (key ++ ".records") r.records.length total
  requireEq (key ++ ".short") n small
  unless r.records.all (recOK j) do throw <| IO.userError (key ++ " record shape")
  return r.records

def auditOpen (start : Nat) (ix : Index) : IO Unit := do
  unless diagOpenOK do throw <| IO.userError "opening coverage"
  for (b,y) in table3 do
    unless openOK ix firstWhite b y do throw <| IO.userError s!"first column failed {b} {y}"
    say start s!"w1={firstWhite} b2={b} w2={y} OK"
  requireEq "first column" table3.length 7
  let mut cache : Cache := default
  let mut ok := 0
  for (w,b,y) in diagOpen do
    let node := makeNode ix (sortPts [O,b])
    let (yes,c) := allPass 3 node [w,y] cache
    unless yes do throw <| IO.userError s!"opening failed {w} {b} {y}"
    cache := c
    ok := ok + 1
    if ok % 16 == 0 then say start s!"diagnostic {ok}/152"
  requireEq "adjacent" ok 152
  unless diagTable.all diagOpen.contains do throw <| IO.userError "table 3"
  say start s!"w1={diagWhites.length} table3={diagTable.length} adjacent={ok} all passed"

def main : IO Unit := do
  let start ← IO.monoMsNow
  let r5 ← auditFamilies start
  let rs5 ← auditLevel start 5 (leafIndex r5) 3 129774 344 42295
  let rs4 ← auditLevel start 4 (parentIndex rs5) 3 22514 12 5472
  let rs3 ← auditLevel start 3 (parentIndex rs4) 2 1678 0 214
  let ix := parentIndex rs3
  let rs2 ← auditLevel start 2 ix 2 34 0 4
  unless endsOK rs2 && pairDirs.all (fun v => rs2.any (fun n => n.black == [O,v])) do
    throw <| IO.userError "adjacent pairs"
  auditOpen start ix
  say start "PASS"
