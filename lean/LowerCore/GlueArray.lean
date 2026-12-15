import LowerCore.Accumulate
import LowerCore.PointFacts
import LowerCore.Unions

namespace LB

/-- 一个支撑，或者从已生成的并集再接入索引中一条严格增大的扩张。 -/
inductive Generated (rooted : Bool) (cap : Nat) (bs : List PS) : PS → Prop
  | base {b : PS} (mem : b ∈ bs) (len : b.length ≤ cap) : Generated rooted cap bs b
  | step {q a z v : PS} (prev : Generated rooted cap bs q) (sub : a ∈ parts q)
      (row : z ∈ (bs.foldl (addBlocks rooted cap) ({} : Extensions)).getD (rel rooted a) [])
      (size : z.length + a.length ≤ q.length) (pos : 0 < z.length)
      (bound : z.length + q.length ≤ cap) (eq : v = union q (tr z (basePt rooted a)))
      (length : v.length = z.length + q.length) : Generated rooted cap bs (rel rooted v)

namespace Generated

variable {rooted : Bool} {cap : Nat} {bs : List PS} {s t r : Array Keys} {u q a z v : PS}

def Seen (s : Array Keys) (u : PS) : Prop := u ∈ (s[u.length]?.getD {})

/-- 各层的槽位不变，每个已记录的并集都保留在原槽位。 -/
structure Grows (s t : Array Keys) : Prop where
  size : t.size = s.size
  keep : ∀ u, Seen s u → Seen t u

theorem Grows.refl (s : Array Keys) : Grows s s := ⟨rfl, fun _ h => h⟩

theorem Grows.trans (h : Grows s t) (g : Grows t r) : Grows s r :=
  ⟨g.size.trans h.size, fun u ha => g.keep u (h.keep u ha)⟩

theorem grow_fold {α : Type} {f : Array Keys → α → Array Keys} {xs : List α}
    (mono : ∀ t a, Grows t (f t a)) : Grows s (xs.foldl f s) :=
  keep_fold (Grows s) f xs (fun t a prev => prev.trans (mono t a)) (.refl _)

theorem gain {α : Type} {f : Array Keys → α → Array Keys} {xs : List α} {b : α}
    (mono : ∀ t a, Grows t (f t a)) (hb : b ∈ xs)
    (hit : ∀ t, Grows s t → Seen (f t b) u) : Seen (xs.foldl f s) u := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hb
  rw [List.foldl_append, List.foldl_cons]
  exact (grow_fold (xs := r) mono).keep _ (hit _ (grow_fold mono))

theorem add_grows (s : Array Keys) (q : PS) : Grows s (addUnion s q) := by
  refine ⟨Array.size_modify, ?_⟩
  intro u hu
  unfold Seen addUnion
  rw [Array.getElem?_modify]
  split
  · unfold Seen at hu
    cases e : s[u.length]? with
    | none => rw [e] at hu; exact hu
    | some bucket =>
      rw [e] at hu
      exact Std.HashSet.mem_insert.mpr (.inr hu)
  · exact hu

theorem add_seen (len : u.length < s.size) : Seen (addUnion s u) u := by
  simp [Seen, addUnion, Array.getElem?_modify, Array.getElem?_eq_getElem len]

theorem merge_grows (rooted : Bool) (cap : Nat) (q a : PS) (s : Array Keys) (z : PS) :
    Grows s (mergeBlock rooted cap q a s z) := by
  simp only [mergeBlock]
  split
  · split
    · exact add_grows _ _
    · exact .refl _
  · exact .refl _

theorem one_grows (rooted : Bool) (cap : Nat) (ix : Extensions) (s : Array Keys) (q : PS) :
    Grows s (glueOne rooted cap ix s q) :=
  grow_fold fun _ a => grow_fold (merge_grows rooted cap q a)

theorem size_grows (rooted : Bool) (cap : Nat) (ix : Extensions) (s : Array Keys) (k : Nat) :
    Grows s (glueSize rooted cap ix s k) :=
  grow_fold (one_grows rooted cap ix)

theorem len_rel (rooted : Bool) (v : PS) : (rel rooted v).length = v.length := by
  cases rooted <;> simp [rel]

-- 当循环处理大小 |q| 的槽位时，索引中满足增长条件的一项必被接入。
theorem gain_step {ix : Extensions} (sz : s.size = cap + 1) (sq : Seen s q)
    (sub : a ∈ parts q) (row : z ∈ ix.getD (rel rooted a) [])
    (size : z.length + a.length ≤ q.length) (bound : z.length + q.length ≤ cap)
    (eq : v = union q (tr z (basePt rooted a))) (length : v.length = z.length + q.length) :
    Seen (glueSize rooted cap ix s q.length) (rel rooted v) := by
  unfold glueSize
  apply gain (one_grows rooted cap ix) (Std.HashSet.mem_toList.mpr sq)
  intro t ht
  unfold glueOne
  apply gain (fun _ b => grow_fold (merge_grows rooted cap q b)) sub
  intro r hr
  apply gain (merge_grows rooted cap q a) row
  intro w hw
  simp only [mergeBlock, decide_eq_true size, decide_eq_true bound, Bool.and_self, ite_true,
    ← eq, length, beq_self_eq_true]
  apply add_seen
  rw [hw.size, hr.size, ht.size, sz, len_rel, length]
  omega

def stage (rooted : Bool) (cap : Nat) (bs : List PS) (n : Nat) : Array Keys :=
  let levels := bs.foldl addUnion (Array.replicate (cap+1) {})
  let ix := bs.foldl (addBlocks rooted cap) {}
  (List.range n).foldl (glueSize rooted cap ix) levels

theorem stage_size (rooted : Bool) (cap : Nat) (bs : List PS) (n : Nat) :
    (stage rooted cap bs n).size = cap + 1 := by
  simp only [stage]
  rw [(grow_fold (size_grows _ _ _)).size, (grow_fold add_grows).size, Array.size_replicate]

theorem stage_grows {i j : Nat} (le : i ≤ j) :
    Grows (stage rooted cap bs i) (stage rooted cap bs j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [stage, List.range_add, List.foldl_append]
  exact grow_fold (size_grows _ _ _)

theorem stage_succ (rooted : Bool) (cap : Nat) (bs : List PS) (n : Nat) :
    stage rooted cap bs (n+1) =
      glueSize rooted cap (bs.foldl (addBlocks rooted cap) {}) (stage rooted cap bs n) n := by
  simp [stage, List.range_succ]

theorem staged (g : Generated rooted cap bs u) :
    u.length ≤ cap ∧ Seen (stage rooted cap bs u.length) u := by
  induction g with
  | @base b mem len =>
    refine ⟨len, (stage_grows (Nat.zero_le _)).keep _ ?_⟩
    simp only [stage, List.range_zero, List.foldl_nil]
    apply gain add_grows mem
    intro t ht
    apply add_seen
    rw [ht.size, Array.size_replicate]
    omega
  | @step q a z v _ sub row size pos bound eq length ih =>
    have len := (len_rel rooted v).trans length
    have early : q.length + 1 ≤ (rel rooted v).length := by omega
    refine ⟨by omega, (stage_grows early).keep _ ?_⟩
    rw [stage_succ]
    exact gain_step (stage_size _ _ _ _) ih.2 sub row size bound eq length

theorem mem (g : Generated rooted cap bs u) :
    ∃ us ∈ (glued rooted cap bs).toList, u ∈ us := by
  obtain ⟨len, hu⟩ := g.staged
  have full : Seen (glued rooted cap bs) u := (stage_grows len).keep _ hu
  unfold Seen at full
  cases e : (glued rooted cap bs)[u.length]? with
  | none => simp [e] at full
  | some us =>
    rw [e] at full
    exact ⟨us, Array.mem_def.mp (Array.mem_of_getElem? e), full⟩

end Generated
end LB
