import LowerCore.Game

namespace LB

variable {p q z : Pt} {a b : PS}

@[simp] theorem minus_plus (p q : Pt) : minus (plus p q) q = p := by
  simp [minus, plus]
@[simp] theorem plus_minus (p q : Pt) : plus (minus p q) q = p := by
  simp [minus, plus]
@[simp] theorem plus_O (p : Pt) : plus p O = p := by simp [plus, O]
@[simp] theorem O_plus (p : Pt) : plus O p = p := by simp [plus, O]
@[simp] theorem minus_O (p : Pt) : minus p O = p := by simp [minus, O]
@[simp] theorem minus_self (p : Pt) : minus p p = O := by simp [minus, O]
@[simp] theorem plus_eq_plus {p q z : Pt} : plus p z = plus q z ↔ p = q :=
  ⟨fun h => by simpa using congrArg (minus · z) h, congrArg (plus · z)⟩
@[simp] theorem minus_eq_minus {p q z : Pt} : minus p z = minus q z ↔ p = q :=
  ⟨fun h => by simpa using congrArg (plus · z) h, congrArg (minus · z)⟩
@[simp] theorem mem_tr : p ∈ tr a z ↔ minus p z ∈ a := by
  simp only [tr, List.mem_map]
  exact ⟨by rintro ⟨q,h,rfl⟩; simpa, fun h => ⟨_, h, plus_minus _ _⟩⟩
@[simp] theorem mem_untr : p ∈ untr a z ↔ plus p z ∈ a := by
  simp only [untr, List.mem_map]
  exact ⟨by rintro ⟨q,h,rfl⟩; simpa, fun h => ⟨_, h, minus_plus _ _⟩⟩
@[simp] theorem tr_untr (a : PS) (z : Pt) : tr (untr a z) z = a := by
  simp [tr, untr, Function.comp_def]
@[simp] theorem untr_tr (a : PS) (z : Pt) : untr (tr a z) z = a := by
  simp [tr, untr, Function.comp_def]
@[simp] theorem tr_O (a : PS) : tr a O = a := by simp [tr]
@[simp] theorem untr_O (a : PS) : untr a O = a := by simp [untr]
@[simp] theorem length_tr (a : PS) (z : Pt) : (tr a z).length = a.length := by simp [tr]
@[simp] theorem length_untr (a : PS) (z : Pt) : (untr a z).length = a.length := by simp [untr]
@[simp] theorem length_norm (a : PS) : (norm a).length = a.length := by simp [norm]
theorem anchor_tr (ha : a ≠ []) (z : Pt) : anchor (tr a z) = plus (anchor a) z := by
  cases a <;> simp_all [anchor, tr]
@[simp] theorem anchor_norm (a : PS) : anchor (norm a) = O := by
  cases a <;> simp [anchor, norm, untr]
@[simp] theorem tr_norm (a : PS) : tr (norm a) (anchor a) = a := tr_untr _ _
@[simp] theorem norm_tr (a : PS) (z : Pt) : norm (tr a z) = norm a := by
  by_cases ha : a = []
  · subst a; rfl
  unfold norm
  rw [anchor_tr ha]
  simp [tr, untr, Function.comp_def, plus, minus]
  intros; omega
@[simp] theorem mem_sortPts : p ∈ sortPts a ↔ p ∈ a := by simp [sortPts]
@[simp] theorem mem_inter : p ∈ inter a b ↔ p ∈ a ∧ p ∈ b := by simp [inter]
@[simp] theorem mem_diff : p ∈ diff a b ↔ p ∈ a ∧ p ∉ b := by simp [diff]
@[simp] theorem mem_union : p ∈ union a b ↔ p ∈ a ∨ p ∈ b := by simp [union]
@[simp] theorem sub_eq_true : sub a b = true ↔ a ⊆ b := by simp [sub, List.subset_def]
@[simp] theorem mem_parts : b ∈ parts a ↔ b.Sublist a := by
  induction a generalizing b with
  | nil => simp [parts]
  | cons x xs ih =>
    simp only [parts, List.mem_append, List.mem_map, List.sublist_cons_iff]
    simp only [ih, eq_comm (a := b), and_comm]

theorem eraseDups_nodup (a : PS) : a.eraseDups.Nodup := by
  suffices ∀ s : PS, s.Nodup → (List.eraseDupsBy.loop (· == ·) a s).Nodup from
    this [] .nil
  induction a with
  | nil => exact fun s h => (List.reverse_perm s).symm.nodup h
  | cons p l ih =>
    intro s hs
    rw [List.eraseDupsBy.loop]
    split
    · exact ih _ hs
    · rename_i h
      exact ih _ (List.nodup_cons.mpr ⟨by intro hp; simp only [List.any_eq_false] at h; exact h _ hp (by simp), hs⟩)

theorem sortPts_nodup (a : PS) : (sortPts a).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup (eraseDups_nodup _)
theorem sorted_nd (h : sortPts a = a) : a.Nodup := h ▸ sortPts_nodup a
theorem nodup_tr (h : a.Nodup) (z : Pt) : (tr a z).Nodup := by
  simpa [List.Nodup, tr, List.pairwise_map] using h
theorem nodup_untr (h : a.Nodup) (z : Pt) : (untr a z).Nodup := by
  simpa [List.Nodup, untr, List.pairwise_map] using h

private def Ordered (a : PS) : Prop := a.Pairwise fun x y => (!beforePt y x) = true
private theorem ordered (a : PS) : Ordered (sortPts a) := by
  apply List.pairwise_mergeSort (le := fun p q => !beforePt q p)
  · intro a b c; simp [beforePt]; omega
  · intro a b; simp [beforePt]; omega
private theorem ordered_eq (ha : Ordered a) (hb : Ordered b)
    (na : a.Nodup) (nb : b.Nodup) (h : ∀ p, p ∈ a ↔ p ∈ b) : a = b := by
  apply List.Perm.eq_of_pairwise _ ha hb ((List.perm_ext_iff_of_nodup na nb).mpr h)
  intro a b _ _; simp [beforePt, Prod.ext_iff]; omega

theorem sortPts_eq (h : ∀ p, p ∈ a ↔ p ∈ b) : sortPts a = sortPts b :=
  ordered_eq (ordered _) (ordered _) (sortPts_nodup _) (sortPts_nodup _) (by simpa only [mem_sortPts] using h)
private theorem fixed (h : Ordered a) (nd : a.Nodup) : sortPts a = a :=
  ordered_eq (ordered _) h (sortPts_nodup _) nd (by simp)
@[simp] theorem sortPts_sortPts (a : PS) : sortPts (sortPts a) = sortPts a :=
  fixed (ordered _) (sortPts_nodup _)
theorem sortPts_sublist (ha : sortPts a = a) (h : b.Sublist a) : sortPts b = b :=
  fixed (List.Pairwise.sublist h (show Ordered a from ha ▸ ordered a)) ((sorted_nd ha).sublist h)

theorem sortPts_tr (a : PS) (z : Pt) : sortPts (tr a z) = tr (sortPts a) z := by
  refine ordered_eq (ordered _) ?_ (sortPts_nodup _) (nodup_tr (sortPts_nodup _) _) (by simp)
  unfold Ordered tr
  rw [List.pairwise_map]
  exact List.Pairwise.imp (by intro p q; simp [beforePt, plus]) (ordered a)

theorem sortPts_untr (a : PS) (z : Pt) : sortPts (untr a z) = untr (sortPts a) z := by
  have h := congrArg (untr · z) (sortPts_tr (untr a z) z)
  simpa using h.symm

theorem subset_parts (ha : sortPts a = a) (hb : sortPts b = b) (h : b ⊆ a) :
    b ∈ parts a := by
  have he : sortPts (inter a b) = sortPts b :=
    sortPts_eq fun _ => by rw [mem_inter, and_iff_right_of_imp (fun hx => h hx)]
  rw [sortPts_sublist ha (show (inter a b).Sublist a from List.filter_sublist), hb] at he
  exact mem_parts.mpr (he ▸ (show (inter a b).Sublist a from List.filter_sublist))

theorem sep_diff (h : Sep a b) : diff b a = b := by
  apply List.filter_eq_self.mpr
  intro p hp
  simp; exact fun ha => h ha hp

end LB
