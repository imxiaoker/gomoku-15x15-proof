import Gomoku.Packed

namespace Gomoku.GKPC

theorem vcf_grow {X : Board} {i j : Nat} (h : VCF X i) (le : i ≤ j) : VCF X j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i; exact h
  | succ j ih =>
    by_cases e : i = j+1
    · rwa [← e]
    exact (ih (by omega)).mono

-- lo = 0 表示尚无成功记录。hi = 0 是所有局面都不成功的零深度。
structure Limits where
  lo : Nat
  hi : Nat

abbrev Cache := Array (Option (Key × Limits))
def newCache (n := 524288) : Cache := Array.replicate n none

def Limits.OK (X : Board) (b : Limits) : Prop :=
  (b.lo ≠ 0 → VCF X b.lo) ∧ ¬ VCF X b.hi

-- 混合两个完整位集的各个 64 位字。槽号可碰撞，不参与相等性判断。
@[inline] def keyHash (x : Key) : Nat :=
  let mix (a : Nat) : UInt64 :=
    mixHash (mixHash a.toUInt64 (a >>> 64).toUInt64)
            (mixHash (a >>> 128).toUInt64 (a >>> 192).toUInt64)
  (mixHash (mix x.blackMask) (mix x.whiteMask)).toNat

@[inline] def slot (n : Nat) (key : Key) := keyHash key % n

@[inline] def lookup (m : Cache) (key : Key) : Limits :=
  match m[slot m.size key]?.getD none with
  | some (k, limits) => if key = k then limits else ⟨0,0⟩
  | none => ⟨0,0⟩

def Valid (m : Cache) : Prop :=
  ∀ (i : Nat) (k : Key) (b : Limits), m[i]? = some (some (k,b)) → Limits.OK k.board b

theorem init_ok (n : Nat) : Valid (newCache n) := by
  intro i k b hit
  rw [newCache, Array.getElem?_replicate] at hit
  split at hit <;> cases hit

theorem limit0 (X : Board) : Limits.OK X ⟨0,0⟩ := by simp [Limits.OK, VCF]

theorem lookup_ok {m : Cache} (valid : Valid m) (key : Key) :
    Limits.OK key.board (lookup m key) := by
  unfold lookup
  cases e : m[slot m.size key]? with
  | none => exact limit0 _
  | some v =>
    cases v with
    | none => exact limit0 _
    | some pair =>
      rcases pair with ⟨k,b⟩
      by_cases eq : key = k
      · subst k
        simpa using valid _ _ _ e
      · simpa [eq] using limit0 key.board

@[inline] def probe (m : Cache) (key : Key) (k : Nat) : Option Bool :=
  let l := lookup m key
  if l.lo ≠ 0 ∧ l.lo ≤ k then some true
  else if k ≤ l.hi then some false else none

theorem probe_ok {m : Cache} {key : Key} {k : Nat} {answer : Bool}
    (valid : Valid m) (hit : probe m key k = some answer) :
    answer = true ↔ VCF key.board k := by
  have ok := lookup_ok valid key
  unfold probe at hit
  dsimp only at hit
  split at hit
  · rename_i pos
    cases hit
    exact iff_of_true rfl (vcf_grow (ok.1 pos.1) pos.2)
  split at hit
  · rename_i neg
    cases hit
    exact iff_of_false (by decide) (fun h => ok.2 (vcf_grow h neg))
  contradiction

@[inline] def Limits.learn (old : Limits) (k : Nat) (ans : Bool) : Limits :=
  if ans then ⟨if old.lo = 0 then k else min old.lo k, old.hi⟩
  else ⟨old.lo, max old.hi k⟩

theorem Limits.learn_ok {X : Board} {l : Limits} {k : Nat} {a : Bool}
    (ok : l.OK X) (correct : a = true ↔ VCF X k) : (l.learn k a).OK X := by
  cases a with
  | true =>
    have yes := correct.mp rfl
    simp only [learn, ↓reduceIte, OK]
    refine ⟨fun ne => ?_, ok.2⟩
    by_cases z : l.lo = 0
    · simpa [z] using yes
    simp only [z, ↓reduceIte, Nat.min_def]
    split
    · exact ok.1 z
    · exact yes
  | false =>
    have no : ¬ VCF X k := fun h => Bool.false_ne_true (correct.mpr h)
    simp only [learn, Bool.false_eq_true, ↓reduceIte, OK]
    refine ⟨ok.1, ?_⟩
    rw [Nat.max_def]
    split
    · exact no
    · exact ok.2

-- 递归完成后从新表重读槽位。搜索子树可能已经覆盖原槽。
def remember (m : Cache) (key : Key) (k : Nat) (ans : Bool) : Cache :=
  let entry := (lookup m key).learn k ans
  m.setIfInBounds (slot m.size key) (some (key, entry))

theorem remember_ok {m : Cache} {key : Key} {k : Nat} {answer : Bool}
    (valid : Valid m) (correct : answer = true ↔ VCF key.board k) :
    Valid (remember m key k answer) := by
  intro i p b e
  unfold remember at e
  dsimp only at e
  rw [Array.getElem?_setIfInBounds] at e
  split at e
  · split at e
    · cases e
      exact Limits.learn_ok (lookup_ok valid _) correct
    contradiction
  exact valid _ _ _ e

end Gomoku.GKPC
