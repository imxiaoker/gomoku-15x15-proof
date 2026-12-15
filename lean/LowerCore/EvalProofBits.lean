import LowerCore.Monotone
import LowerCore.PointFacts

/-! 对任意有限点域证明位掩码的精确含义，不预设域大小。
交集的 `none` 和 `some 0` 分别表示没有失败行、失败行无公共点。 -/
namespace LB.EV

private theorem bit_index (zs : List (Pt × Nat)) (t : Bits) (p : Pt) (i : Nat) :
    ((zs.foldl (fun t z => t.insert z.1 (t.getD z.1 0 ||| (1 <<< z.2))) t).getD p 0).testBit i =
      true ↔ (t.getD p 0).testBit i = true ∨ (p, i) ∈ zs := by
  induction zs generalizing t with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨q, k⟩ := z
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases h : q = p
    · subst q
      simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, or_assoc, eq_comm (a := i)]
    · simp [h, Ne.symm h]

theorem bit_at (d : PS) (p : Pt) (i : Nat) :
    ((bits d).getD p 0).testBit i = true ↔ d[i]? = some p := by
  unfold bits
  rw [bit_index]
  simp [List.mem_zipIdx_iff_getElem?]

theorem nonzero_bit (m : Nat) : m ≠ 0 ↔ ∃ i, m.testBit i = true := by
  refine ⟨fun h => ⟨_, Nat.testBit_log2 h⟩, ?_⟩
  rintro ⟨i, hi⟩ rfl
  simp at hi

theorem indexed (d : PS) (p : Pt) : (bits d).getD p 0 ≠ 0 ↔ p ∈ d := by
  simp only [nonzero_bit, bit_at, List.mem_iff_getElem?]

private theorem bit_union (t : Bits) (ps : PS) (acc i : Nat) :
    (ps.foldl (fun a p => a ||| t.getD p 0) acc).testBit i = true ↔
      acc.testBit i = true ∨ ∃ p ∈ ps, (t.getD p 0).testBit i = true := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    simp [or_assoc]

theorem bit_mask (d ps : PS) (i : Nat) :
    (mask (bits d) ps).testBit i = true ↔ ∃ p ∈ ps, d[i]? = some p := by
  unfold mask
  rw [bit_union]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, bit_at]

theorem code_hits {x w h : PS} {hs : List PS} (hw : Sep x w) (hh : h ∈ hs) :
    mask (bits (scopeOf x hs)) w &&& mask (bits (scopeOf x hs)) h ≠ 0 ↔ Hits h w := by
  simp only [nonzero_bit, Nat.testBit_and, Bool.and_eq_true, bit_mask]
  constructor
  · rintro ⟨i, ⟨p, hp, hi⟩, q, hq, hj⟩
    have eq := Option.some.inj (hi.symm.trans hj)
    exact ⟨q, hq, eq ▸ hp⟩
  · rintro ⟨p, hh', hw'⟩
    have hp : p ∈ scopeOf x hs :=
      mem_scopeOf.mpr ⟨⟨h, hh, hh'⟩, fun hx => hw hx hw'⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    exact ⟨i, ⟨p, hw', hi⟩, p, hh', hi⟩

theorem mem_project {ix : Index} {x w : PS} {p : Pt} :
    p ∈ project (makeNode ix x) w ↔ p ∈ w ∧ p ∈ (makeNode ix x).scope := by
  have enc : (makeNode ix x).enc = bits (makeNode ix x).scope := by cases ix <;> rfl
  simp only [project, enc, List.mem_filter, bne_iff_ne, indexed]

/-- 对没有失败行的前缀，不限制后续交集的任何一位。 -/
def Available (s : Option Nat) (i : Nat) : Prop :=
  ∀ m, s = some m → m.testBit i = true

@[simp] theorem available_none (i : Nat) : Available none i := by simp [Available]

@[simp] theorem available_some (m i : Nat) :
    Available (some m) i ↔ m.testBit i = true := by simp [Available]

theorem bit_meet (acc : Option Nat) (h i : Nat) :
    (meet acc h).testBit i = true ↔ Available acc i ∧ h.testBit i = true := by
  cases acc <;> simp [meet]

/-- 逐行扫描后有无失败行以及每一位能否保留。顶层和内部层共用该契约。 -/
structure Scan {α : Type} (ok : α → Prop) (code : α → Nat) (rs : List α)
    (acc out : Option Nat) : Prop where
  empty : out = none ↔ acc = none ∧ ∀ r ∈ rs, ok r
  atBit : ∀ i, Available out i ↔ Available acc i ∧
    ∀ r ∈ rs, ¬ok r → (code r).testBit i = true

namespace Scan
variable {α : Type} {ok : α → Prop} {code : α → Nat} {rs : List α}
  {acc out : Option Nat} {r : α}

theorem nil : Scan ok code [] acc acc :=
  ⟨by simp, fun i => by simp⟩

theorem zero : Scan ok code rs (some 0) (some 0) :=
  ⟨by simp, fun i => by simp⟩

theorem keep (hr : ok r) (tail : Scan ok code rs acc out) :
    Scan ok code (r :: rs) acc out := by
  refine ⟨?_, fun i => ?_⟩
  · simp [tail.empty, hr]
  · simp [tail.atBit, hr]

theorem cut (hr : ¬ok r) (tail : Scan ok code rs (some (meet acc (code r))) out) :
    Scan ok code (r :: rs) acc out := by
  refine ⟨?_, fun i => ?_⟩
  · simp [tail.empty, hr]
  · simp [tail.atBit, hr, bit_meet, and_assoc]

end Scan

end LB.EV
