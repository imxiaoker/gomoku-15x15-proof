import LowerCore.DeriveProofRoots

/-! §6.4 标记递归。对一个固定目标白点并集 V，取所有包含于 V 的保留项。
沿一条路径只标记这些项的公共点，其余点选一个避开它的项。 -/
namespace LB.Back
open ReqBuild

variable {fs : List PS} {room : Nat} {v k : PS}

def Common (fs : List PS) (v k : PS) : Prop := ∀ h ∈ fs, h ⊆ v → k ⊆ h

def Reached (fs : List PS) (v : PS) (leaves : Leaves) : Prop :=
  ∃ e ∈ leaves, Common fs v e.1 ∧ e.2 ⊆ v

def Fits (fs : List PS) (v : PS) (room : Nat) : Prop :=
  ∀ k, k.Nodup → Common fs v k → k.length ≤ room

theorem visit_keeps (f : List PS) (room : Nat) (todo j k v : PS) (seen : Leaves) :
    seen ⊆ visit f room todo j k v seen := by
  induction todo generalizing j k v seen with
  | nil => rw [visit]; exact List.subset_cons_of_subset _ (.refl _)
  | cons x xs ih =>
    rw [visit]
    split
    · exact ih _ _ _ _
    split
    · exact .refl _
    apply fold_keep (P := fun s => seen ⊆ s)
    · split
      · exact ih _ _ _ _
      · exact .refl _
    · intro s h _ prev
      split
      · exact prev.trans (ih _ _ _ _)
      · exact prev

theorem reached_mono {s t : Leaves} (st : s ⊆ t) (ok : Reached fs v s) :
    Reached fs v t := by
  obtain ⟨e, he, h1, h2⟩ := ok
  exact ⟨e, st he, h1, h2⟩

theorem avoiding (x : Pt) (hk : Common fs v k) (no : ¬Common fs v (k ++ [x])) :
    ∃ h ∈ fs, h ⊆ v ∧ x ∉ h ∧ k ⊆ h := by
  apply Classical.byContradiction
  intro absent
  apply no
  intro h hh hv q hq
  rcases List.mem_append.mp hq with hq | hq
  · exact hk h hh hv hq
  · have : q = x := List.mem_singleton.mp hq
    subst q
    exact Classical.byContradiction fun nx => absent ⟨h, hh, hv, nx, hk h hh hv⟩

-- 已完成叶的交可能严格小于最终要覆盖的交。因此这里只要求它的标记点都在
-- 目标公共点内。另外，递归中 f 可按任意顺序访问，包括先按白集大小排序。
theorem visit_complete {f : List PS} (all : fs ⊆ f) (fit : Fits fs v room)
    (todo j k cur : PS) (seen : Leaves) (nd : (k ++ todo).Nodup)
    (hk : Common fs v k) (hv : cur ⊆ v) :
    Reached fs v (visit f room todo j k cur seen) := by
  induction todo generalizing j k cur seen with
  | nil =>
    rw [visit]
    exact ⟨(k, cur), by simp, hk, hv⟩
  | cons x xs ih =>
    have skip : (k ++ xs).Nodup := nd.sublist ((List.sublist_cons_self x xs).append_left k)
    rw [visit]
    split
    · exact ih _ _ _ _ skip hk hv
    split
    · rename_i pruned
      obtain ⟨e, he, hc⟩ := List.any_eq_true.mp pruned
      obtain ⟨eq, sub⟩ := (Bool.and_eq_true _ _).mp hc
      exact ⟨e, he, by rw [eq_of_beq eq]; exact hk, (sub_eq_true.mp sub).trans hv⟩
    by_cases mark : Common fs v (k ++ [x])
    · have both : (k ++ [x] ++ xs).Nodup := by simpa using nd
      have space : k.length < room := by
        have bound := fit _ (both.sublist (List.sublist_append_left _ _)) mark
        simpa [Nat.lt_iff_add_one_le] using bound
      apply fold_keep (P := Reached fs v)
      · rw [ite_eq_left space]
        exact ih _ _ _ _ both mark hv
      · intro s h _ prev
        split
        · exact reached_mono (visit_keeps _ _ _ _ _ _ _) prev
        · exact prev
    · obtain ⟨h, hh, subh, hx, subk⟩ := avoiding x hk mark
      apply fold_hit (P := Reached fs v) (all hh)
      · intro s
        rw [ite_eq_left (by simp [hx, subk])]
        refine ih _ _ _ _ skip hk ?_
        intro q hq
        exact (mem_union.mp hq).elim (fun h => hv h) (fun h => subh h)
      · intro s g prev
        split
        · exact reached_mono (visit_keeps _ _ _ _ _ _ _) prev
        · exact prev

theorem inter_first (first : PS) (rest : List PS) :
    (rest.foldl inter first).Sublist first ∧
    ∀ h ∈ rest, (rest.foldl inter first) ⊆ h := by
  induction rest generalizing first with
  | nil => exact ⟨.refl _, by simp⟩
  | cons a rest ih =>
    obtain ⟨sl, lower⟩ := ih (inter first a)
    refine ⟨sl.trans List.filter_sublist, ?_⟩
    intro h hh
    rcases List.mem_cons.mp hh with rfl | hr
    · exact fun _ hq => (mem_inter.mp (sl.subset hq)).2
    · exact lower h hr

theorem derive_complete (nd : RowsND fs) (has : Refined fs v) (fit : Fits fs v room) :
    Reached fs v (derive fs room) := by
  cases fs with
  | nil => obtain ⟨_, h, _⟩ := has; cases h
  | cons first rest =>
    obtain ⟨sl, lower⟩ := inter_first first rest
    have bound : (rest.foldl inter first).length ≤ room := by
      apply fit _ ((nd first (by simp)).sublist sl)
      intro h hh _
      rcases List.mem_cons.mp hh with rfl | hr
      · exact sl.subset
      · exact lower h hr
    rw [derive]
    split
    · omega
    obtain ⟨h, hh, hv⟩ := has
    have incl : first :: rest ⊆ (first :: rest).mergeSort
        (fun a b => a.length <= b.length) :=
      fun _ hm => (List.mergeSort_perm _ _).mem_iff.mpr hm
    apply fold_hit (P := Reached (first :: rest) v) (incl hh)
    · intro s
      exact visit_complete incl fit h h [] h s (nd h hh) (by simp [Common]) hv
    · exact fun _ _ => reached_mono (visit_keeps _ _ _ _ _ _ _)

end LB.Back
