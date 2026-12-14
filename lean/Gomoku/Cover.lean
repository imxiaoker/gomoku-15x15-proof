import Gomoku.Replay

namespace Gomoku.GKPC
open Color

variable {x : Packed} {X : Board} {β : Int} {cap : Nat} {p : Cell}
  {L : List Cell} {R : Cell → Prop} {m : Nat}

-- IMM 转换成集合运算。无成五点时保留所有空点，一个点时只须检查挡点。
def Immediate (X : Board) (β : Int) (p : Cell) : Prop :=
  2 ≤ β ∧ ∃ q, FP X black q ∧ q ≠ p

def afterImm (x : Packed) (β : Int) : Nat :=
  if 2 ≤ β then
    match classify (x.fp black) with
    | .zero => x.free
    | .one q => bit q
    | .many => 0
  else x.free

theorem afterImm_ok (h : Models x X) :
    Marks (afterImm x β) (fun p => X p = none ∧ ¬ Immediate X β p) := by
  unfold afterImm
  split
  · rename_i pos
    have size := classify_ok (h.fp black)
    cases k : classify (x.fp black) <;> rw [k, AsSize] at size
    · apply h.free.congr
      intro p
      exact ⟨fun hp => ⟨hp, fun ⟨_,q,f,_⟩ => size ⟨q,f⟩⟩, And.left⟩
    · rename_i q
      apply (singleton q).congr
      intro p
      constructor
      · intro e; subst p
        exact ⟨size.1.1, fun ⟨_,a,fa,ne⟩ => ne (size.2 a fa)⟩
      · rintro ⟨_, miss⟩
        by_cases e : p = q
        · exact e
        exact (miss ⟨pos,q,size.1, Ne.symm e⟩).elim
    · apply Codes.zero.congr
      intro p
      exact iff_of_false id (fun hit => hit.2 ⟨pos, size.reply p⟩)
  · rename_i small
    exact h.free.congr fun p => ⟨fun hp => ⟨hp,fun im => small im.1⟩, And.left⟩

-- 白方已经显式列出的点另按父预算核对，不能再走任何隐式捷径。
def pending (x : Packed) (β : Int) (L : List Cell) (region explicitMask : Nat) :=
  let a := minus (afterImm x β) explicitMask
  if L.isEmpty then a else a &&& region

def NeedsSearch (X : Board) (β : Int) (L : List Cell) (R E : Cell → Prop) (p : Cell) :=
  X p = none ∧ ¬ E p ∧ ¬ Immediate X β p ∧ ¬ (L ≠ [] ∧ ¬ R p)

theorem pending_ok {E : Cell → Prop} {skip : Nat}
    (h : Models x X) (a : Marks m R) (b : Marks skip E) :
    Marks (pending x β L m skip) (NeedsSearch X β L R E) := by
  have first := (afterImm_ok (β := β) h).diff b
  unfold pending
  split
  · rename_i nil
    have eq := List.isEmpty_iff.mp nil
    apply first.congr
    intro p; unfold NeedsSearch; grind
  · rename_i n
    have ne : L ≠ [] := fun e => n (List.isEmpty_iff.mpr e)
    apply (first.inter a).congr
    intro p; unfold NeedsSearch; grind

def deep (x : Packed) (cap : Nat) (β : Int) (p : Cell) : Test :=
  let k := vcfDepth β cap
  if 2 ≤ k then search k (x.add white p) else answer false

def Deep (X : Board) (cap : Nat) (β : Int) (p : Cell) : Prop :=
  2 ≤ vcfDepth β cap ∧ VCF (put X white p) (vcfDepth β cap)

theorem deep_ok (h : Models x X) (free : X p = none) :
    Solves (deep x cap β p) (Deep X cap β p) := by
  unfold deep Deep
  dsimp only
  split
  · rename_i pos
    exact (search_ok _ (h.add free white)).congr (and_iff_right pos).symm
  · rename_i n
    exact no fun he => n he.1

def resolve (x : Packed) (cap : Nat) (β : Int) (L : List Cell) (skip : Nat)
    (nested : Cell → Test) : Test :=
  match checkLine L x β with
  | none => answer false
  | some mask =>
    requireAll (fun p => orElseTest (deep x cap β p) (nested p))
      (points (pending x β L mask skip))

def Resolves (X : Board) (cap : Nat) (β : Int) (L : List Cell) (E N : Cell → Prop) : Prop :=
  ∃ R, LineOK X L β R ∧
    ∀ p, X p = none → ¬ E p → Basic X p L R β cap ∨ N p

theorem line_unique {S : Cell → Prop} (a : LineOK X L β R) (b : LineOK X L β S) :
    R = S := by
  rcases a with ⟨e,rfl⟩ | ⟨t,_⟩ <;> rcases b with ⟨e',rfl⟩ | ⟨t',_⟩
  · rfl
  · exact (t'.nonempty e).elim
  · exact (t.nonempty e').elim
  · exact t.unique t'

theorem resolve_ok {skip : Nat} {E N : Cell → Prop} {sub : Cell → Test}
    (h : Models x X) (mask : Marks skip E)
    (ih : ∀ p, X p = none → Solves (sub p) (N p)) :
    Solves (resolve x cap β L skip sub) (Resolves X cap β L E N) := by
  unfold resolve
  cases hit : checkLine L x β with
  | none =>
    apply no
    rintro ⟨S, s, _⟩
    obtain ⟨_, ok, _⟩ := checkLine_complete h s
    rw [hit] at ok; contradiction
  | some bits =>
    obtain ⟨R, line, reg⟩ := checkLine_sound h hit
    have pend := pending_ok (β := β) (L := L) h reg mask
    let remain := points (pending x β L bits skip)
    have ready (p) (mem : p ∈ remain) := ((mem_points pend p).mp mem).1
    have check : Solves
        (requireAll (fun p => orElseTest (deep x cap β p) (sub p)) remain)
        (∀ p ∈ remain, Deep X cap β p ∨ N p) :=
      requireAll_ok fun p mem =>
        (deep_ok h (ready p mem)).alt (ih p (ready p mem))
    apply check.congr
    constructor
    · intro tests
      refine ⟨R, line, fun p free unlisted => ?_⟩
      by_cases im : Immediate X β p
      · exact .inl (.inl im)
      by_cases via : L ≠ [] ∧ ¬ R p
      · exact .inl (.inr (.inl via))
      have mem := (mem_points pend p).mpr ⟨free,unlisted,im,via⟩
      exact (tests p mem).imp_left fun v => .inr (.inr v)
    · rintro ⟨S, chk, all⟩ p mem
      have eq := line_unique line chk
      subst S
      obtain ⟨free, unlisted, im, via⟩ := (mem_points pend p).mp mem
      rcases all p free unlisted with (a | b | d) | n
      · exact (im a).elim
      · exact (via b).elim
      · exact .inl d
      · exact .inr n

end Gomoku.GKPC
