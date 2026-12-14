import Gomoku.Memo

namespace Gomoku.GKPC
open Color

-- 组合短路检查时传递同一张表，不在分支失败时丢弃已验证的子结果。
abbrev Test := Cache → Bool × Cache

def Solves (f : Test) (P : Prop) : Prop :=
  ∀ m, Valid m → Valid (f m).2 ∧ ((f m).1 = true ↔ P)

@[inline] def answer (b : Bool) : Test := fun m => (b,m)

def trySome {α : Type} (f : α → Test) : List α → Test
  | [], m => (false,m)
  | a :: xs, m =>
    let (ok,next) := f a m
    if ok then (true,next) else trySome f xs next

def requireAll {α : Type} (f : α → Test) : List α → Test
  | [], m => (true,m)
  | a :: xs, m =>
    let (ok,next) := f a m
    if ok then requireAll f xs next else (false,next)

variable {P Q : Prop} {f : Test} {α : Type}

theorem Solves.congr (h : Solves f P) (eq : P ↔ Q) : Solves f Q := by
  intro m valid
  obtain ⟨v,t⟩ := h m valid
  exact ⟨v,t.trans eq⟩

theorem solved {b : Bool} (h : b = true ↔ P) : Solves (answer b) P :=
  fun _ valid => ⟨valid,h⟩

theorem yes (h : P) : Solves (answer true) P := solved (iff_of_true rfl h)
theorem no (h : ¬ P) : Solves (answer false) P := solved (iff_of_false (by decide) h)

theorem trySome_ok {g : α → Test} {xs : List α} {R : α → Prop}
    (all : ∀ a ∈ xs, Solves (g a) (R a)) :
    Solves (trySome g xs) (∃ a ∈ xs, R a) := by
  induction xs with
  | nil => exact no (by simp)
  | cons y ys ih =>
    intro m valid
    obtain ⟨nv, prop⟩ := all y (by simp) m valid
    obtain ⟨tv,r⟩ := ih (fun x e => all x (List.mem_cons_of_mem _ e)) _ nv
    rw [trySome]
    cases h : g y m with
    | mk ok next =>
      rw [h] at nv prop tv r
      cases ok
      · simp only [Bool.false_eq_true, false_iff] at prop
        exact ⟨tv, r.trans (by simp [prop])⟩
      · exact ⟨nv, iff_of_true rfl ⟨y, by simp, prop.mp rfl⟩⟩

theorem requireAll_ok {g : α → Test} {xs : List α} {R : α → Prop}
    (all : ∀ a ∈ xs, Solves (g a) (R a)) :
    Solves (requireAll g xs) (∀ a ∈ xs, R a) := by
  induction xs with
  | nil => exact yes (by simp)
  | cons y ys ih =>
    intro m valid
    obtain ⟨nv, prop⟩ := all y (by simp) m valid
    obtain ⟨tv,r⟩ := ih (fun x e => all x (List.mem_cons_of_mem _ e)) _ nv
    rw [requireAll]
    cases h : g y m with
    | mk ok next =>
      rw [h] at nv prop tv r
      cases ok
      · exact ⟨nv, iff_of_false Bool.false_ne_true
          (fun cover => Bool.false_ne_true (prop.mpr (cover y (by simp))))⟩
      · have py : R y := prop.mp rfl
        exact ⟨tv, r.trans (by simp [py])⟩

@[inline] def orElseTest (a b : Test) : Test := fun m =>
  let (ok,next) := a m
  if ok then (true,next) else b next

theorem Solves.alt {g : Test} (a : Solves f P) (b : Solves g Q) :
    Solves (orElseTest f g) (P ∨ Q) := by
  intro m valid
  obtain ⟨nv,p⟩ := a m valid
  obtain ⟨tv,q⟩ := b _ nv
  unfold orElseTest
  cases h : f m with
  | mk ok next =>
    rw [h] at nv p tv q
    cases ok
    · have np : ¬ P := fun hp => Bool.false_ne_true (p.mpr hp)
      exact ⟨tv, q.trans (by simp [np])⟩
    · exact ⟨nv, iff_of_true rfl (Or.inl (p.mp rfl))⟩

def cached (key : Key) (k : Nat) (eval : Test) : Test := fun m =>
  match probe m key k with
  | some ans => (ans, m)
  | none =>
    let (ans, m') := eval m
    (ans, remember m' key k ans)

theorem cached_ok {key : Key} {k : Nat} (correct : Solves f (VCF key.board k)) :
    Solves (cached key k f) (VCF key.board k) := by
  intro m valid
  unfold cached
  cases e : probe m key k with
  | some ans => exact ⟨valid, probe_ok valid e⟩
  | none =>
    obtain ⟨nv,p⟩ := correct m valid
    exact ⟨remember_ok nv p, p⟩

-- 把位集分为零、一、至少两个互异的点。
inductive Size where
  | zero
  | one (f : Cell)
  | many

@[inline] def classify (m : Nat) : Size :=
  if m = 0 then .zero else if dropTop m = 0 then .one (pick m) else .many

def AsSize (X : Board) : Size → Prop
  | .zero => ¬ HasFP X black
  | .one f => SingleFP X f
  | .many => DoubleFP X

theorem classify_ok {X : Board} {m : Nat} (h : Marks m (FP X black)) :
    AsSize X (classify m) := by
  unfold classify
  split
  · rename_i e
    exact fun hit => (marked_exists h).mpr hit e
  rename_i nz
  have fp := h.top nz
  split
  · rename_i small
    refine ⟨fp, fun p hp => ?_⟩
    have on : On m (cellId p) := (has_iff h p).mpr hp
    have eq : cellId p = m.log2 := by
      by_cases e : cellId p = m.log2
      · exact e
      have other := (on_drop nz).mpr ⟨on,e⟩
      simp [On, small] at other
    rw [pick, ← eq, at_index]
  · rename_i many
    obtain ⟨active, diff⟩ := (on_drop nz).mp (Nat.testBit_log2 many)
    refine ⟨_, fp, _, ((h _).mp active).2, fun e => ?_⟩
    have eq := congrArg cellId e
    rw [index_at (h.bound _ active), index_at (h.bound _ (Nat.testBit_log2 nz))] at eq
    exact diff eq

theorem Single_not_double {X : Board} {p : Cell} (one : SingleFP X p) : ¬ DoubleFP X := by
  rintro ⟨a, ha, b, hb, ne⟩
  exact ne ((one.2 b hb).trans (one.2 a ha).symm)

end Gomoku.GKPC
