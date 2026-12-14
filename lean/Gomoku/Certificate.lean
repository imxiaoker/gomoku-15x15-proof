import Gomoku.Default
import Gomoku.Symmetry

namespace Gomoku
open Color

def cellId (p : Cell) := 15 * p.1.val + p.2.val

structure Ref where
  id : Nat
  sym : Sym
  deriving Repr, DecidableEq

structure WhitePart where
  line : List Cell
  templates : List Template
  replies : List (Cell × Ref)
  deriving Repr

def WhitePart.Empty (W : WhitePart) : Prop :=
  W.line = [] ∧ W.templates = [] ∧ W.replies = []

inductive Body where
  | M (m : Cell) (W : WhitePart)
  | V
  | W (part : WhitePart)
  deriving Repr

structure Node where
  bound : Nat
  body : Body
  deriving Repr

def Body.turn : Body → Color
  | .M .. | .V => black
  | .W _ => white

structure Certificate where
  cap : Nat
  root : Ref
  blacks : List Cell
  whites : List Cell
  nodes : Array Node
  deriving Repr

-- 格式 §3。抽象值仍需满足大小、深度、编号和显式表顺序限制。
def WhitePart.WF (W : WhitePart) (n : Nat) : Prop :=
  W.line.length ≤ 32 ∧ W.templates.length ≤ 4 ∧
  (∀ t ∈ W.templates, Template.Valid 4 t) ∧
  W.replies.length ≤ 255 ∧
  W.replies.Pairwise (fun a b => cellId a.1 < cellId b.1) ∧
  (∀ e ∈ W.replies, e.2.id < n ∧ e.2.id < 2^29)

def Node.WF (u : Node) (n : Nat) : Prop :=
  1 ≤ u.bound ∧ u.bound ≤ 225 ∧
  match u.body with
  | .M _ part | .W part => part.WF n
  | .V => True

def Certificate.WF (C : Certificate) : Prop :=
  C.cap ≤ 12 ∧ C.nodes.size < 2^32 ∧ C.root.id < C.nodes.size ∧
  C.blacks.length ≤ 255 ∧ C.whites.length ≤ 255 ∧
  ∀ u ∈ C.nodes, u.WF C.nodes.size

def Certificate.board (C : Certificate) : Board := fun p =>
  if p ∈ C.blacks then some black else if p ∈ C.whites then some white else none

def Certificate.turn (C : Certificate) : Color :=
  if C.blacks.length = C.whites.length then black else white

def Counts (X : Board) (t : Color) : Prop :=
  match t with
  | black => stones X black = stones X white
  | white => stones X black = stones X white + 1

def Certificate.RootOK (C : Certificate) : Prop :=
  C.blacks.Nodup ∧ C.whites.Nodup ∧ (∀ p ∈ C.blacks, p ∉ C.whites) ∧
  (C.blacks.length = C.whites.length ∨ C.blacks.length = C.whites.length + 1) ∧
  Live C.board

structure Request where
  ref : Ref
  actual : Board
  budget : Int

def Request.localBoard (r : Request) := r.ref.sym.inv.act r.actual
def Certificate.start (C : Certificate) : Request := ⟨C.root, C.board, 225⟩

def children (Q : Board) (β : Int) (W : WhitePart) : List Request :=
  W.replies.map fun e => ⟨e.2, put Q white e.1, β - 1⟩

-- 语法层要求显式表严格递增。提取全部显式引用，保留格点次序。
-- 成五的 M 由 Checked 要求白方部分为空，故不会产生子引用。
def jobs (X : Board) (u : Node) : List Request :=
  match u.body with
  | .M m part => children (put X black m) ((u.bound : Int) - 1) part
  | .V => []
  | .W part => children X u.bound part

def Covered (cap : Nat) (Q : Board) (β : Int) (W : WhitePart) (R : Cell → Prop) (w : Cell) : Prop :=
  Basic Q w W.line R β cap ∨ ∃ t ∈ W.templates, DEFOK cap 4 Q w t β

-- 一切在显式表中的白着都由 children 产生引用，不能改用隐式规则跳过引用。
-- 非显式着只关心能否覆盖，无需对命题层的四种规则分配计数。
structure WhiteOK (cap : Nat) (Q : Board) (β : Int) (W : WhitePart) : Prop where
  available : ∃ v, Q v = none
  safe : ¬ HasFP Q white
  explicitFree : ∀ e ∈ W.replies, Q e.1 = none
  lineAndCover : ∃ R, LineOK Q W.line β R ∧
    ∀ w, Q w = none → (∀ r, (w, r) ∉ W.replies) → Covered cap Q β W R w

def Checked (cap : Nat) (X : Board) (u : Node) : Prop :=
  Counts X u.body.turn ∧
  match u.body with
  | .M m part =>
    X m = none ∧
    ((FP X black m ∧ part.Empty) ∨
     (¬ FP X black m ∧ WhiteOK cap (put X black m) ((u.bound : Int) - 1) part))
  | .V => VCF X (vcfDepth ((u.bound : Int) + 1) cap)
  | .W part => WhiteOK cap X u.bound part

-- 格式 §4。表格的值只记录棋形，轮走方由结点和子数决定。
abbrev Registry := Nat → Option Board
def blank : Registry := fun _ => none
def register (D : Registry) (r : Request) : Registry := fun j =>
  if j = r.ref.id then some r.localBoard else D j

-- 栈首是下一次引用。fresh 在登记之后、父层剩余任务之前压入所有子引用。
-- 只为接受路径定义关系，解析错误和拒绝时报告的第一条错误代码不在谓词内。
inductive Visit (C : Certificate) : Registry → List Request → Registry → Prop where
  | done (D : Registry) : Visit C D [] D
  | revisit {D Z : Registry} {r : Request} {rest : List Request} {u : Node}
      (node : C.nodes[r.ref.id]? = some u)
      (same : D r.ref.id = some r.localBoard)
      (within : (u.bound : Int) ≤ r.budget)
      (next : Visit C D rest Z) : Visit C D (r :: rest) Z
  | fresh {D Z : Registry} {r : Request} {rest : List Request} {u : Node}
      (node : C.nodes[r.ref.id]? = some u)
      (newSlot : D r.ref.id = none)
      (within : (u.bound : Int) ≤ r.budget)
      (checked : Checked C.cap r.localBoard u)
      (next : Visit C (register D r) (jobs r.localBoard u ++ rest) Z) :
      Visit C D (r :: rest) Z

structure Accepted (C : Certificate) (Z : Registry) : Prop where
  syntaxOK : C.WF
  rootOK : C.RootOK
  dfs : Visit C blank [C.start] Z
  reached : ∀ i, i < C.nodes.size → ∃ X, Z i = some X

-- 界为 1 的非终局 M 给显式子结点的预算为 -1。
theorem low_budget (X : Board) (p : Cell) (r : Ref) (L : List Cell) (ts : List Template) :
    children X ((1 : Int) - 1) ⟨L, ts, [(p,r)]⟩ =
      [⟨r, put X white p, -1⟩] := by rfl

end Gomoku
