import Std

namespace LB

abbrev Pt := Int × Int
abbrev PS := List Pt
abbrev ReqTable := Std.HashMap PS (List PS)
abbrev Keys := Std.HashSet PS

def O : Pt := (0, 0)
@[inline] def plus (p q : Pt) : Pt := (p.1 + q.1, p.2 + q.2)
@[inline] def minus (p q : Pt) : Pt := (p.1 - q.1, p.2 - q.2)
def tr (a : PS) (p : Pt) : PS := a.map (plus · p)
def untr (a : PS) (p : Pt) : PS := a.map (minus · p)
def anchor (a : PS) : Pt := a.headD O
def norm (a : PS) : PS := untr a (anchor a)

def beforePt (p q : Pt) : Bool :=
  p.1 < q.1 || (p.1 == q.1 && p.2 < q.2)

def sortPts (a : PS) : PS :=
  a.eraseDups.mergeSort (fun p q => !beforePt q p)

def union (a b : PS) : PS := sortPts (a ++ b)
def inter (a b : PS) : PS := a.filter (fun p => b.contains p)
def diff (a b : PS) : PS := a.filter (fun p => !b.contains p)
def sub (a b : PS) : Bool := a.all (fun p => b.contains p)

def parts : PS → List PS
  | [] => [[]]
  | p :: xs =>
    let r := parts xs
    r ++ r.map (p :: ·)

def putMin (hs : List PS) (h : PS) : List PS :=
  if hs.any (fun g => sub g h) then hs else h :: hs.filter (fun g => !sub h g)

end LB
