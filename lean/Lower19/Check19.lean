import LowerCore.RecordExec
import Lower19.ReqExec
import Lower19.Table3

namespace LB
open EV

def endsOK (rs : Records) : Bool :=
  rs.all fun r => pairDirs.any fun v => r.black == [O, v]

def openOK (ix : Index) (w b y : Pt) : Bool :=
  let x := sortPts [O,b]
  let t := makeNode ix x
  y != O && y != b && y != w && (allPass 3 t [w,y] default).1

def seven (ix : Index) (rows : List (Pt × Pt)) : Bool :=
  neighbors.all fun b =>
    b == firstWhite || rows.any fun e => b == e.1 && openOK ix firstWhite b e.2

def runLevels (ix : Index) (d j : Nat) (rows : List (Pt × Pt)) : Bool :=
  indexOK ix j &&
  let ks := candidates ix j
  let rs := (classify ix d ks).records
  rs.all (recOK j) &&
  match j with
  | 0 | 1 => false
  | 2 => endsOK rs && seven ix rows
  | i+3 => runLevels (parentIndex rs) (d+1) (i+2) rows

def check19 (rows : List (Pt × Pt)) : Bool :=
  validFamily terminalRaw 7 &&
  let r7 := reduceReq terminalRaw 7
  validFamily r7 7 &&
  let r6 := stepReq r7 6
  validFamily r6 6 &&
  let r5 := stepReq r6 5
  validFamily r5 5 && runLevels (leafIndex r5) 0 5 rows

end LB
