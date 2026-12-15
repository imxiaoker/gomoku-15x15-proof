import LowerCore.GlueProof
import LowerCore.Classification

namespace LB
open EV

variable {ix : Index} {j k : Nat} {u t ds : PS} {ks : Keys}

private theorem extras_keeps (h : t ∈ ks) : t ∈ extras u k ds ks := by
  induction ds generalizing u k ks with
  | nil => simp [extras, h]
  | cons y ys ih =>
    cases k with
    | zero => simp [extras,h]
    | succ k => rw [extras]; exact ih (ih h)

private theorem extras_gain (hs : sortPts t = t) (nd : u.Nodup)
    (sub : u ⊆ t) (len : t.length ≤ k + u.length)
    (avail : ∀ p ∈ t, p ∉ u → p ∈ ds) (ks : Keys) :
    norm t ∈ extras u k ds ks := by
  have finish {ks : Keys} {u : PS} (sub : u ⊆ t) (h : t ⊆ u) : norm t ∈ ks.insert (norm (sortPts u)) := by
    have eq : sortPts u = t := (sortPts_eq (fun _ => ⟨fun hx => sub hx,fun hx => h hx⟩)).trans hs
    simp [eq]
  induction ds generalizing u k ks with
  | nil =>
    rw [extras]
    apply finish sub
    intro p hp
    exact Classical.byContradiction (fun h => List.not_mem_nil (avail p hp h))
  | cons y ys ih =>
    cases k with
    | zero =>
      rw [extras]
      apply finish sub
      intro p hp
      apply Classical.byContradiction; intro hn
      have nd' : (p::u).Nodup := List.nodup_cons.mpr ⟨hn,nd⟩
      have le := nd'.length_le_of_subset (show p::u ⊆ t from List.cons_subset.mpr ⟨hp,sub⟩)
      rw [List.length_cons] at le; omega
    | succ k =>
      rw [extras]
      by_cases hy : y ∈ t ∧ y ∉ u
      · refine ih (List.nodup_cons.mpr ⟨hy.2,nd⟩) (List.cons_subset.mpr ⟨hy.1,sub⟩)
          (by rw [List.length_cons]; omega) ?_ _
        intro p hp hu
        have h := mt List.mem_cons.mpr hu
        exact (List.mem_cons.mp (avail p hp (fun m => h (.inr m)))).resolve_left
          (fun he => h (.inl he))
      · apply extras_keeps
        refine ih nd sub len ?_ ks
        intro p hp hu
        exact (List.mem_cons.mp (avail p hp hu)).resolve_left (by rintro rfl; exact hy ⟨hp,hu⟩)

private theorem extend_keeps (ix : Index) (j : Nat) (ks : Keys) (u : PS) (h : t ∈ ks) :
    t ∈ extend ix j ks u := by
  unfold extend; split
  · simp [h]
  · exact extras_keeps h

private theorem extend_gain (ht : sortPts t = t) (lt : t.length ≤ j)
    (su : sortPts u = u) (sub : u ⊆ t) (rest : diff t u ⊆ (makeNode ix u).scope) (ks : Keys) :
    norm t ∈ extend ix j ks (norm u) := by
  unfold extend; split
  · rename_i eq
    have hu := mem_parts.mp (subset_parts ht su sub)
    have e := hu.eq_of_length_le (by simp only [beq_iff_eq,length_norm] at eq; omega)
    simp [e]
  · have normeq : norm (untr t (anchor u)) = norm t := by
      have h := norm_tr (untr t (anchor u)) (anchor u)
      rw [tr_untr] at h; exact h.symm
    rw [← normeq]
    refine extras_gain (by rw [sortPts_untr,ht]) (show (norm u).Nodup from nodup_untr (sorted_nd su) _) ?_
      (by simp only [length_untr,length_norm]; omega) ?_ ks
    · intro p hp
      exact mem_untr.mpr (sub (mem_untr.mp hp))
    · intro p hp hn
      apply (scope_tr ix (anchor u) p).mp
      rw [tr_norm]
      exact rest (mem_diff.mpr ⟨mem_untr.mp hp,fun h => hn (mem_untr.mpr h)⟩)

theorem tested_of_index (ok : indexOK ix j = true) :
    ∀ t, Candidate ix j t → norm t ∈ candidates ix j := by
  intro t ht
  obtain ⟨st,lt,u,su,ne,built,sub,rest⟩ := ht
  have sz : ∀ b ∈ supports ix, j < 2*b.length := by
    intro b hb
    have h := List.all_eq_true.mp ok b hb
    simp only [shapeOK,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1
  obtain ⟨us,mem,h⟩ := glued_false su ne
    (Nat.le_trans ((sorted_nd su).length_le_of_subset sub) lt) sz built
  unfold candidates
  rw [← Array.foldl_toList]
  simp only [Std.HashSet.fold_eq_foldl_toList]
  exact gain_fold (fun ks : Keys => norm t ∈ ks) _ _
    (fun _ _ => keep_fold _ _ _ (extend_keeps ix j)) mem
    (fun ks => gain_fold _ _ _ (extend_keeps ix j) (Std.HashSet.mem_toList.mpr h)
      (extend_gain st lt su sub rest) ks) _

end LB
