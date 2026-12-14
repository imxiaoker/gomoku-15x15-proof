import Gomoku.NodeTest

namespace Gomoku.GKPC
open Color

structure Work where
  ref : Ref
  pos : Packed
  budget : Int

-- 每个待处理引用都保留尚未做逆变换的实际棋形。
inductive Stack : List Work → List Request → Prop where
  | nil : Stack [] []
  | push {t : List Work} {r : List Request} {a : Ref} {β : Int} {x : Packed} {X : Board}
      (model : Models x X) (tail : Stack t r) :
      Stack (⟨a,x,β⟩::t) (⟨a,X,β⟩::r)

def schedule (x : Packed) (β : Int) (es : List (Cell × Ref)) (tail : List Work) :=
  (es.map fun e => Work.mk e.2 (x.add white e.1) (β-1)) ++ tail

def expand (x : Packed) (u : Node) (tail : List Work) : List Work :=
  match u.body with
  | .M p W => schedule (x.add black p) ((u.bound:Int)-1) W.replies tail
  | .W W => schedule x u.bound W.replies tail
  | .V => tail

variable {t : List Work} {r : List Request} {x : Packed} {X : Board}

theorem schedule_ok {W : WhitePart} (model : Models x X) (tail : Stack t r)
    (β : Int) (free : ∀ e ∈ W.replies, X e.1 = none) :
    Stack (schedule x β W.replies t) (children X β W ++ r) := by
  unfold schedule children
  revert free
  induction W.replies with
  | nil => exact fun _ => tail
  | cons e es ih =>
    intro free
    exact .push (model.add (free e (by simp)) white)
      (ih (fun a ha => free a (List.mem_cons_of_mem _ ha)))

theorem expand_ok {u : Node} {cap : Nat} (h : Models x X) (tail : Stack t r)
    (ok : Checked cap X u) : Stack (expand x u t) (jobs X u ++ r) := by
  rcases u with ⟨b,B⟩
  cases B with
  | V => exact tail
  | W W => exact schedule_ok (W:=W) h tail _ ok.2.explicitFree
  | M p W =>
    have free : ∀ e ∈ W.replies, put X black p e.1 = none := by
      rcases ok.2.2 with ⟨_,term⟩ | ⟨_,next⟩
      · simp [term.2.2]
      · exact next.explicitFree
    exact schedule_ok (W:=W) (h.add ok.2.1 black) tail _ free

abbrev Table := Array (Option Key)

def slotAt (d : Table) (i : Nat) : Option Key := d[i]?.getD none
def interpret (d : Table) : Registry := fun i => (slotAt d i).map Key.board

theorem replicate_ok (n : Nat) : interpret (Array.replicate n none) = blank := by
  funext i
  simp only [interpret,slotAt,Array.getElem?_replicate,blank]
  split <;> rfl

theorem write_ok {d : Table} {q : Request} {k : Key}
    (valid : q.ref.id < d.size) (ok : k.board = q.localBoard) :
    interpret (d.setIfInBounds q.ref.id (some k)) = register (interpret d) q := by
  funext j
  by_cases e : q.ref.id = j
  · subst j
    simp [interpret,slotAt,valid,register,ok]
  · simp [interpret,slotAt,register,e,Ne.symm e]

theorem all_ok {d : Table} (all : d.all Option.isSome = true) :
    ∀ i, i < d.size → ∃ X, interpret d i = some X := by
  intro i h
  obtain ⟨k,eq⟩ := Option.isSome_iff_exists.mp (Array.all_eq_true.mp all i h)
  exact ⟨k.board, by simp [interpret,slotAt,Array.getElem?_eq_getElem h,eq]⟩

end Gomoku.GKPC
