import LowerCore.Basic

/-! 论文 §6.3–6.4。测试按平移归一的支撑分组。每个节点有自己的点域，
用任意精度自然数编码该域的子集。深度从要求族向开局递增。 -/
namespace LB.EV

abbrev Bits := Std.HashMap Pt Nat

def bits (ps : PS) : Bits :=
  ps.zipIdx.foldl (fun t z =>
    t.insert z.1 (t.getD z.1 0 ||| (1 <<< z.2))) (∅ : Bits)

def mask (t : Bits) (ps : PS) : Nat :=
  ps.foldl (fun acc p => acc ||| t.getD p 0) 0

structure Link (α : Type) where
  gap : Pt
  offset : Pt
  child : α

inductive Node where
  | leaf (black scope : PS) (enc : Bits) (hits : List Nat)
  | inner (black scope : PS) (enc : Bits) (rows : List (Nat × Link Node))

def Node.black : Node → PS
  | .leaf x _ _ _ | .inner x _ _ _ => x

def Node.scope : Node → PS
  | .leaf _ d _ _ | .inner _ d _ _ => d

def Node.enc : Node → Bits
  | .leaf _ _ t _ | .inner _ _ t _ => t

abbrev Records := List Node
abbrev Table := Std.HashMap PS (List (Link Node))

inductive Index where
  | top (r : ReqTable)
  | prev (r : Table)

def leafIndex (r : ReqTable) : Index := .top r

-- 以删点后的支撑为基准，连同标签和子记录的坐标系一起平移。
def addLink (n : Node) (r : Table) (p : Pt) : Table :=
  let b := n.black.erase p
  let a := anchor b
  let k := norm b
  let e : Link Node := ⟨minus p a, minus O a, n⟩
  r.insert k (e :: r.getD k [])

def parentIndex (ns : Records) : Index :=
  .prev (ns.foldl (fun r n => n.black.foldl (addLink n) r) ∅)

def supports : Index → List PS
  | .top r => r.keys
  | .prev r => r.keys

def shiftLink (a : Pt) (e : Link Node) : Link Node :=
  ⟨plus e.gap a, plus e.offset a, e.child⟩

def active {α : Type} (r : Std.HashMap PS (List α)) (shift : Pt → α → α)
    (x : PS) : List α :=
  (parts x).flatMap fun b =>
    if b.isEmpty then [] else (r.getD (norm b) []).map (shift (anchor b))

def domain (e : Link Node) : PS := e.gap :: tr e.child.scope e.offset

def scopeOf (x : PS) (ds : List PS) : PS :=
  diff (sortPts ds.flatten) x

-- 依赖域取全部活跃行的并，再扣掉 X。即使某行的域全被黑占也保留该行。
def makeNode (ix : Index) (x : PS) : Node :=
  match ix with
  | .top r =>
    let hs := active r (fun a h => tr h a) x
    let d := scopeOf x hs
    let t := bits d
    .leaf x d t (hs.map (mask t))
  | .prev r =>
    let es := active r shiftLink x
    let d := scopeOf x (es.map domain)
    let t := bits d
    .inner x d t (es.map (fun e => (mask t (domain e), e)))

-- 一轮自底向上的计算只使用一个固定的子表环境。缓存仅用于非叶子记录。
structure Cache where
  entries : Std.HashMap (Nat × PS × PS) Bool := ∅
  hits : Nat := 0
  misses : Nat := 0
  leaves : Nat := 0
  deriving Inhabited

def Cache.size (c : Cache) : Nat := c.entries.size

abbrev Runner := Node → PS → Cache → Bool × Cache

def project (n : Node) (w : PS) : PS :=
  w.filter (fun p => n.enc.getD p 0 != 0)

def memo (depth : Nat) (run : Runner) (n : Node) (w : PS) (c : Cache) : Bool × Cache :=
  if depth == 0 then run n w c else
  let u := project n w
  let k := (depth, n.black, u)
  match c.entries[k]? with
  | some b => (b, {c with hits := c.hits + 1})
  | none =>
    let (b, c') := run n u {c with misses := c.misses + 1}
    if c'.size < 1500000 then (b, {c' with entries := c'.entries.insert k b})
    else (b, c')

-- none 表示弃权已经成功。some 0 表示有失败行，但它们没有公共可选点。
@[inline] def meet (acc : Option Nat) (h : Nat) : Nat :=
  match acc with
  | none => h
  | some m => m &&& h

def leafCommon (w : Nat) : List Nat → Option Nat → Option Nat
  | [], acc => acc
  | h :: hs, acc =>
    if w &&& h != 0 then leafCommon w hs acc else
    let m := meet acc h
    if m == 0 then some 0 else leafCommon w hs (some m)

def fails (run : Runner) (e : Link Node) (w : PS) (c : Cache) : Bool × Cache :=
  if w.contains e.gap then (false, c)
  else run e.child (untr w e.offset) c

abbrev Rows := List (Nat × Link Node)

def passed (run : Runner) (w : PS) : Rows → Cache → Bool × Cache
  | [], c => (true, c)
  | (_, e) :: es, c =>
    let (b, c') := fails run e w c
    if b then (false, c') else passed run w es c'

def common (run : Runner) (w : PS) :
    Rows → Option Nat → Cache → Option Nat × Cache
  | [], acc, c => (acc, c)
  | (h, e) :: es, acc, c =>
    let (b, c') := fails run e w c
    if !b then common run w es acc c' else
    let m := meet acc h
    if m == 0 then (some 0, c') else common run w es (some m) c'

-- 内层失败行的依赖域只给出必要条件。尝试同一个白着后须重查所有行。
def unresolved (run : Runner) (es : Rows) (t : Bits) (m : Nat) (w : PS) :
    PS → Cache → Bool × Cache
  | [], c => (true, c)
  | p :: ps, c =>
    if m &&& t.getD p 0 == 0 || w.contains p then unresolved run es t m w ps c
    else
      let (ok, c') := passed run (p :: w) es c
      if ok then (false, c') else unresolved run es t m w ps c'

def eval : Nat → Runner
  | 0 => fun n w c =>
    match n with
    | .leaf _ _ t hs =>
      (leafCommon (mask t w) hs none == some 0, {c with leaves := c.leaves + 1})
    | .inner .. => (true, c)
  | d + 1 => fun n w c =>
    match n with
    | .leaf .. => (true, c)
    | .inner _ ps t es =>
      let run := memo d (eval d)
      let (s, c') := common run w es none c
      match s with
      | none => (false, c')
      | some 0 => (true, c')
      | some m => unresolved run es t m w ps c'

-- 白二已落下时直接查测试，不再给白方一次应答机会。
def allPass : Nat → Runner
  | 0 => fun n w c =>
    match n with
    | .leaf _ _ t hs =>
      let u := mask t w
      (hs.all (fun h => u &&& h != 0), c)
    | .inner .. => (false, c)
  | d + 1 => fun n w c =>
    match n with
    | .leaf .. => (false, c)
    | .inner _ _ _ es => passed (memo d (eval d)) w es c

end LB.EV
