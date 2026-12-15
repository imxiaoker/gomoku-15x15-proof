import LowerCore.DeriveProofSearch

/-! 由固定根、固定并 U 的标记路径得到一条蕴含目标行的要求。
对表的归并始终跟踪白集的包含关系，允许早先的叶被更强的行替代。 -/
namespace LB.Back
open ReqBuild

variable {t d : ReqTable} {m : Nat} {a h k : PS} {rs : List Pair}

def Target (t : ReqTable) (m : Nat) (rs : List Pair) : List PS :=
  projected (roots t m) (carrier rs)

theorem carrier_support (rs : List Pair) : carrier rs ⊆ support rs :=
  fun _ h => mem_union.mpr (.inl h)

theorem carrier_length (bound : (support rs).length ≤ m) : (carrier rs).length ≤ m :=
  Nat.le_trans ((sortPts_nodup _).length_le_of_subset (carrier_support rs)) bound

theorem white_bound {r : Pair} (hr : r ∈ rs) :
    diff r.2 (carrier rs) ⊆ whites rs :=
  fun _ h => mem_whites.mpr ⟨r, hr, (mem_diff.mp h).1⟩

-- 对每条原行都取得一个更小的投影。于是用 ⋃hᵢ 筛出的保留项的交落在
-- 每个 hᵢ ∖ U 内，无需假设替换后选中的根支撑仍恰好并成 U。
theorem common_subset (good : Good t (m+1)) (src : ∀ r ∈ rs, Root t r)
    (hc : Common (Target t m rs) (whites rs) k) :
    ∀ r ∈ rs, k ⊆ diff r.2 (carrier rs) := by
  intro r hr
  obtain ⟨g, hg, gd⟩ := projected_root good src hr
  exact (hc g hg (gd.trans (white_bound hr))).trans gd

theorem common_support (good : Good t (m+1)) (ne : rs ≠ []) (src : ∀ r ∈ rs, Root t r)
    (hc : Common (Target t m rs) (whites rs) k) :
    k ⊆ support rs := by
  intro p hp
  exact (mem_support ne).mpr (.inr fun r hr =>
    (mem_diff.mp (common_subset good src hc r hr hp)).1)

theorem target_fits (good : Good t (m+1)) (ne : rs ≠ []) (src : ∀ r ∈ rs, Root t r)
    (bound : (support rs).length ≤ m) :
    Fits (Target t m rs) (whites rs) (m - (carrier rs).length) := by
  intro k nd hc
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs ne
  have disj : (k ++ carrier rs).Nodup := by
    refine List.nodup_append.mpr ⟨nd, sortPts_nodup _, ?_⟩
    intro p hp q hq eq
    exact (mem_diff.mp (common_subset good src hc r hr hp)).2 (eq ▸ hq)
  have suba : k ++ carrier rs ⊆ support rs := by
    intro p hp
    exact (List.mem_append.mp hp).elim (fun h => common_support good ne src hc h)
      (fun h => carrier_support rs h)
  apply Nat.le_sub_of_add_le
  rw [← List.length_append]
  exact Nat.le_trans (disj.length_le_of_subset suba) bound

theorem target_leaf (good : Good t (m+1)) (ne : rs ≠ []) (src : ∀ r ∈ rs, Root t r)
    (bound : (support rs).length ≤ m) :
    ∃ e ∈ derive (Target t m rs) (m - (carrier rs).length),
      union (carrier rs) e.1 ⊆ support rs ∧
      diff (union [O] (diff e.2 e.1)) (support rs) ⊆ guards rs := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs ne
  obtain ⟨g, hg, gd⟩ := projected_root good src hr
  have has : Refined (Target t m rs) (whites rs) := ⟨g, hg, gd.trans (white_bound hr)⟩
  obtain ⟨e, he, hc, hv⟩ :=
    derive_complete (projected_nd (roots_nd good) _) has (target_fits good ne src bound)
  refine ⟨e, he, ?_, ?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (fun h => carrier_support rs h)
      (fun h => common_support good ne src hc h)
  · intro p hp
    obtain ⟨h, outside⟩ := mem_diff.mp hp
    rcases mem_union.mp h with atO | inV
    · exact List.mem_cons.mpr (.inl (List.mem_singleton.mp atO))
    · exact List.mem_cons.mpr (.inr (mem_diff.mpr ⟨hv (mem_diff.mp inV).1, outside⟩))

def Contains (a h : PS) (d : ReqTable) : Prop := Refined (d.getD a []) h

theorem emit_keeps (u : PS) (e : Pair) (prev : Contains a h d) :
    Contains a h (emitLeaf d u e) := by
  simp only [Contains, emitLeaf, Std.HashMap.getD_insert]
  split
  · rename_i eq
    rw [eq_of_beq eq]
    exact put_keep _ prev
  · exact prev

theorem emit_new (u : PS) (e : Pair) (d : ReqTable) :
    Contains (norm (union u e.1))
      (untr (union [O] (diff e.2 e.1)) (anchor (union u e.1))) (emitLeaf d u e) := by
  simp only [Contains, emitLeaf, Std.HashMap.getD_insert_self]
  exact put_new _ _

theorem emitAt_keeps (roots : ReqTable) (m : Nat) (u : PS) (prev : Contains a h d) :
    Contains a h (emitAt roots m d u) :=
  fold_keep (P := Contains a h) prev (fun _ e _ => emit_keeps u e)

theorem emitGroup_keeps (roots : ReqTable) (m : Nat) (us : Keys) (prev : Contains a h d) :
    Contains a h (us.fold (emitAt roots m) d) := by
  rw [Std.HashSet.fold_eq_foldl_toList]
  exact fold_keep (P := Contains a h) prev (fun _ u _ => emitAt_keeps roots m u)

theorem inherit_raw (row : Row t a h) (len : a.length ≤ m) :
    Contains a h (rawStep t m) := by
  simp only [rawStep, ← Array.foldl_toList]
  apply fold_keep (P := Contains a h) _ (fun _ us _ => emitGroup_keeps _ _ us)
  refine ⟨h, ?_, .refl _⟩
  unfold Row at row
  rw [Std.HashMap.getD_eq_getD_getElem?] at row ⊢
  rw [Std.HashMap.getElem?_filter]
  simp only [Std.HashMap.getKey_eq, decide_eq_true len]
  cases e : t[a]? <;> simp [e] at row ⊢
  exact row

theorem leaf_raw {e : Pair}
    (inGroup : ∃ us ∈ (glued true m (roots t m).keys).toList, carrier rs ∈ us)
    (he : e ∈ derive (Target t m rs) (m - (carrier rs).length)) :
    Contains (norm (union (carrier rs) e.1))
      (untr (union [O] (diff e.2 e.1)) (anchor (union (carrier rs) e.1))) (rawStep t m) := by
  obtain ⟨us, hs, hu⟩ := inGroup
  simp only [rawStep, ← Array.foldl_toList]
  apply fold_hit (P := Contains _ _) hs
  · intro s
    rw [Std.HashSet.fold_eq_foldl_toList]
    apply fold_hit (P := Contains _ _) (Std.HashSet.mem_toList.mpr hu)
    · intro acc
      unfold emitAt
      exact fold_hit (P := Contains _ _) he (emit_new _ _) (fun _ l => emit_keeps _ l)
    · exact fun _ u => emitAt_keeps _ _ u
  · exact fun _ group => emitGroup_keeps _ _ group

theorem inherit_cover (row : Row t a h) (len : a.length ≤ m) :
    Cover (stepReq t m) a h := by
  obtain ⟨g, hg, gh⟩ := inherit_raw row len
  exact composition (z := O) (reduce_cover (t := rawStep t m) hg len)
    (by simp) (by rw [tr_O]; exact fun _ hq => gh (mem_diff.mp hq).1)

theorem derived_cover (good : Good t (m+1)) (ne : rs ≠ []) (src : ∀ r ∈ rs, Root t r)
    (bound : (support rs).length ≤ m)
    (inGroup : ∃ us ∈ (glued true m (roots t m).keys).toList, carrier rs ∈ us) :
    Cover (stepReq t m) (support rs) (guards rs) := by
  obtain ⟨e, he, suba, subh⟩ := target_leaf good ne src bound
  obtain ⟨g, hg, gh⟩ := leaf_raw inGroup he
  let a := union (carrier rs) e.1
  have nd : a.Nodup := sortPts_nodup _
  have len : (norm a).length ≤ m := by
    rw [length_norm]
    exact Nat.le_trans (nd.length_le_of_subset suba) bound
  apply composition (z := anchor a)
    (reduce_cover (t := rawStep t m) (a := norm a) (h := g) hg len)
  · rw [tr_norm]; exact suba
  · have subg := tr_sub gh (anchor a)
    rw [tr_untr] at subg
    intro q hq
    obtain ⟨qg, nq⟩ := mem_diff.mp hq
    exact subh (mem_diff.mpr ⟨subg qg, nq⟩)

end LB.Back
