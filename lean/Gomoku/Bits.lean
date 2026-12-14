import Gomoku.Parse

namespace Gomoku.GKPC

-- 用自然数承载有限位集。语义同时约束所有高位，不能有棋盘外的伪点。
abbrev On (m i : Nat) : Prop := m.testBit i = true
def Codes {α : Type} (n : Nat) (read : Nat → α) (m : Nat) (P : α → Prop) : Prop :=
  ∀ i, On m i ↔ i < n ∧ P (read i)

@[inline] def flag (i : Nat) : Nat := 1 <<< i
@[inline] def minus (a b : Nat) : Nat := a ^^^ (a &&& b)
@[inline] def dropTop (m : Nat) : Nat := m ^^^ flag m.log2

theorem on_flag {i j : Nat} : On (flag j) i ↔ i = j := by
  rw [On, flag, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

theorem on_or {a b i : Nat} : On (a ||| b) i ↔ On a i ∨ On b i := by simp [On]
theorem on_and {a b i : Nat} : On (a &&& b) i ↔ On a i ∧ On b i := by simp [On]
theorem on_minus {a b i : Nat} : On (minus a b) i ↔ On a i ∧ ¬ On b i := by
  simp only [On, minus, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> decide

theorem top_ge {m i : Nat} (h : On m i) : i ≤ m.log2 := by
  have nz : m ≠ 0 := by intro e; simp [e, On] at h
  by_cases le : i ≤ m.log2
  · exact le
  have smaller := (Nat.log2_lt nz).mp (show m.log2 < i by omega)
  exact False.elim (by have ne := Nat.testBit_lt_two_pow smaller; rw [h] at ne; contradiction)

theorem on_drop {m i : Nat} (nz : m ≠ 0) :
    On (dropTop m) i ↔ On m i ∧ i ≠ m.log2 := by
  have h := Nat.testBit_log2 nz
  by_cases e : i = m.log2
  · subst i
    have p := (on_flag (i := m.log2) (j := m.log2)).mpr rfl
    unfold On at *
    simp [dropTop, h, p]
  · have ne : (flag m.log2).testBit i = false :=
      Bool.eq_false_iff.mpr (fun on => e (on_flag.mp on))
    simp [On, dropTop, ne, e]

theorem drop_lt {m n : Nat} (nz : m ≠ 0) (bound : ∀ i, On m i → i < n+1) :
    ∀ i, On (dropTop m) i → i < n := by
  intro i h
  obtain ⟨on, ne⟩ := (on_drop nz).mp h
  have ht := bound _ (Nat.testBit_log2 nz)
  have le := top_ge on
  omega

-- 只访问置位的下标。fuel 为集合所在空间的位数，每步严格降低最高置位。
def indices : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, m => if m = 0 then [] else m.log2 :: indices n (dropTop m)

theorem mem_indices {n m : Nat} (bound : ∀ i, On m i → i < n) (i : Nat) :
    i ∈ indices n m ↔ On m i := by
  induction n generalizing m with
  | zero =>
    have no : ¬ On m i := fun h => Nat.not_lt_zero i (bound i h)
    simp [indices, no]
  | succ n ih =>
    by_cases e : m = 0
    · simp [e, On, indices]
    rw [indices, ite_eq_right e, List.mem_cons, ih (drop_lt e bound), on_drop e]
    by_cases t : i = m.log2
    · subst i; simp [On, Nat.testBit_log2 e]
    simp [t]

-- 把每个活动下标对应的一行位掩码并入结果，不构造中间列表。
def gather (table : Array Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m =>
    if m = 0 then 0 else table[m.log2]?.getD 0 ||| gather table n (dropTop m)

theorem on_gather {n m : Nat} {t : Array Nat} (bound : ∀ i, On m i → i < n) (j : Nat) :
    On (gather t n m) j ↔ ∃ i, On m i ∧ On (t[i]?.getD 0) j := by
  induction n generalizing m with
  | zero =>
    have no : ∀ i, ¬ On m i := fun i h => Nat.not_lt_zero i (bound i h)
    rw [gather]; simp only [no, false_and, exists_false]; simp [On]
  | succ n ih =>
    by_cases e : m = 0
    · simp [e, On, gather]
    rw [gather, ite_eq_right e, on_or, ih (drop_lt e bound)]
    constructor
    · rintro (hit | ⟨i, h, hit⟩)
      · exact ⟨_, Nat.testBit_log2 e, hit⟩
      · exact ⟨i, ((on_drop e).mp h).1, hit⟩
    · rintro ⟨i, h, hit⟩
      by_cases eq : i = m.log2
      · subst i; exact .inl hit
      exact .inr ⟨i, (on_drop e).mpr ⟨h, eq⟩, hit⟩

namespace Codes
variable {α : Type} {n a b : Nat} {read : Nat → α} {P Q : α → Prop}

theorem bound (h : Codes n read a P) (i : Nat) (on : On a i) : i < n :=
  ((h i).mp on).1

theorem congr (h : Codes n read a P) (f : ∀ p, P p ↔ Q p) : Codes n read a Q :=
  fun i => (h i).trans (and_congr_right fun _ => f _)

theorem union (x : Codes n read a P) (y : Codes n read b Q) :
    Codes n read (a ||| b) (fun p => P p ∨ Q p) := by
  intro i; rw [on_or, x i, y i]; exact and_or_left.symm

theorem inter (x : Codes n read a P) (y : Codes n read b Q) :
    Codes n read (a &&& b) (fun p => P p ∧ Q p) := by
  intro i; rw [on_and, x i, y i]; grind

theorem diff (x : Codes n read a P) (y : Codes n read b Q) :
    Codes n read (minus a b) (fun p => P p ∧ ¬ Q p) := by
  intro i; rw [on_minus, x i, y i]; grind

theorem zero : Codes n read 0 (fun _ => False) := by
  intro i; simp [On]

theorem full : Codes n read (2^n - 1) (fun _ => True) := by
  intro i; simp [On]

theorem top (h : Codes n read a P) (nz : a ≠ 0) : P (read a.log2) :=
  ((h _).mp (Nat.testBit_log2 nz)).2

end Codes

def atId (i : Nat) : Cell := (decodeCell i).getD (0,0)
abbrev Marks := Codes 225 atId
@[inline] def bit (p : Cell) := flag (cellId p)
@[inline] def has (m : Nat) (p : Cell) := m.testBit (cellId p)
@[inline] def pick (m : Nat) := atId m.log2
def points (m : Nat) := (indices 225 m).map atId

theorem id_lt (p : Cell) : cellId p < 225 := by unfold cellId; omega
@[simp] theorem at_index (p : Cell) : atId (cellId p) = p := by simp [atId, decodeCell_id]
theorem index_at {i : Nat} (h : i < 225) : cellId (atId i) = i := by
  simp [atId, decodeCell, h, cellId]; omega

theorem singleton (p : Cell) : Marks (bit p) (fun q => q = p) := by
  intro i
  rw [bit, on_flag]
  refine ⟨fun e => e.symm ▸ ⟨id_lt p, at_index p⟩, ?_⟩
  rintro ⟨lt, eq⟩
  rw [← eq, index_at lt]

variable {P : Cell → Prop} {m : Nat}

theorem has_iff (h : Marks m P) (p : Cell) : has m p = true ↔ P p := by
  change On m (cellId p) ↔ _
  rw [h, at_index, and_iff_right (id_lt p)]

theorem marked_exists (h : Marks m P) : m ≠ 0 ↔ ∃ p, P p := by
  refine ⟨fun nz => ⟨_, h.top nz⟩, ?_⟩
  rintro ⟨p, hp⟩ e
  have t := (has_iff h p).mpr hp
  simp [has, e] at t

theorem mem_points (h : Marks m P) (p : Cell) : p ∈ points m ↔ P p := by
  simp only [points, List.mem_map, mem_indices h.bound]
  constructor
  · rintro ⟨i, active, rfl⟩
    exact ((h i).mp active).2
  · intro hp
    exact ⟨_, (has_iff h p).mpr hp, at_index p⟩

theorem marks_ext {m' : Nat} (h : Marks m P) (g : Marks m' P) : m = m' :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ((h i).trans (g i).symm)

end Gomoku.GKPC
