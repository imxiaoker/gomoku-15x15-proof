import LowerCore.DeriveProofReduce

/-! 每个选根和固定并 U 下的每个投影都有代表。根表保持原点，不再次平移。 -/
namespace LB.Back
open ReqBuild

variable {t d : ReqTable} {m : Nat} {a b h g u : PS} {hs : List PS}
  {p : Pt} {r : Pair} {rs : List Pair}

theorem rootAt_keeps (a : PS) (hs : List PS) (p : Pt) (row : Row d b g) :
    Row (rootAt d a hs p) b g := by
  simp only [rootAt, Row, Std.HashMap.getD_insert]
  split
  · rename_i eq
    rw [eq_of_beq eq]
    exact List.mem_append_right _ row
  · exact row

theorem rootAt_row (d : ReqTable) (a : PS) (p : Pt) (hh : h ∈ hs) :
    Row (rootAt d a hs p) (untr (diff a [p]) p) (untr h p) := by
  simp only [rootAt, Row, Std.HashMap.getD_insert_self]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨h, hh, rfl⟩)

theorem root_row (good : Good t (m+1)) (hr : Root t r) :
    Row (roots t m) r.1 r.2 := by
  obtain ⟨a, h, p, row, hp, rfl⟩ := hr
  obtain ⟨lo, hi, _⟩ := good _ _ row
  obtain ⟨hs, he, hh⟩ := row_iff.mp row
  rw [roots, Std.HashMap.fold_eq_foldl_toList]
  apply fold_hit (P := fun s => Row s (untr (diff a [p]) p) (untr h p)) he
  · intro d
    simp only [decide_eq_true lo, decide_eq_true hi, Bool.and_self, ite_true]
    apply fold_hit (P := fun s => Row s (untr (diff a [p]) p) (untr h p)) hp
    · exact fun s => rootAt_row s a p hh
    · exact fun _ q => rootAt_keeps _ _ q
  · intro d e prev
    split
    · exact fold_keep (P := fun s => Row s (untr (diff a [p]) p) (untr h p)) prev
        (fun _ q _ => rootAt_keeps _ _ q)
    · exact prev

def TableND (t : ReqTable) : Prop := ∀ a h, Row t a h → h.Nodup

theorem roots_nd (good : Good t (m+1)) : TableND (roots t m) := by
  rw [roots, Std.HashMap.fold_eq_foldl_toList]
  apply fold_keep (P := TableND)
  · intro a h row
    simp [Row] at row
  intro d e he prev
  split
  · apply fold_keep (P := TableND) prev
    intro s p _ ih b h row
    simp only [rootAt, Row, Std.HashMap.getD_insert] at row
    split at row
    · rcases List.mem_append.mp row with orig | old
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp orig
        exact nodup_untr (good e.1 g (row_iff.mpr ⟨e.2, he, hg⟩)).2.2.2.2.2 p
      · exact ih _ _ old
    · exact ih _ _ row
  · exact prev

theorem root_sorted (good : Good t (m+1)) (hr : Root t r) : sortPts r.1 = r.1 := by
  obtain ⟨a, h, p, row, _, rfl⟩ := hr
  exact (sortPts_untr _ p).trans (congrArg (untr · p)
    (sortPts_sublist (good a h row).2.2.1 List.filter_sublist))

theorem root_nonempty (good : Good t (m+1)) (hr : Root t r) : r.1 ≠ [] := by
  obtain ⟨a, h, p, row, _, rfl⟩ := hr
  intro e
  have suba : a ⊆ [p] := by
    intro q hq
    apply Classical.byContradiction
    intro hn
    have he : minus q p ∈ untr (diff a [p]) p := by simp [hq, hn]
    exact List.ne_nil_of_mem he e
  have bound := (sorted_nd (good a h row).2.2.1).length_le_of_subset suba
  have lo := (good a h row).1
  simp at bound
  omega

theorem row_key (row : Row d b g) : b ∈ d.keys := by
  obtain ⟨_, he, _⟩ := row_iff.mp row
  rw [Std.HashMap.mem_keys, Std.HashMap.mem_iff_isSome_getElem?,
    Std.HashMap.mem_toList_iff_getElem?_eq_some.mp he]
  rfl

theorem carrier_nonempty (good : Good t (m+1)) (ne : rs ≠ [])
    (src : ∀ r ∈ rs, Root t r) : carrier rs ≠ [] := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs ne
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (root_nonempty good (src r hr))
  exact List.ne_nil_of_mem (mem_carrier.mpr ⟨r, hr, hq⟩)

theorem carrier_sorted (rs : List Pair) : sortPts (carrier rs) = carrier rs :=
  sortPts_sortPts _

theorem carrier_part (hr : r ∈ rs) : r.1 ⊆ carrier rs :=
  fun _ h => mem_carrier.mpr ⟨r, hr, h⟩

theorem carrier_blocks (good : Good t (m+1)) (src : ∀ r ∈ rs, Root t r) :
    ∀ p ∈ carrier rs, ∃ b ∈ (roots t m).keys, sortPts b = b ∧ b ⊆ carrier rs ∧ p ∈ b := by
  intro p hp
  obtain ⟨r, hr, hq⟩ := mem_carrier.mp hp
  exact ⟨r.1, row_key (root_row good (src r hr)), root_sorted good (src r hr),
    carrier_part hr, hq⟩

def RowsND (f : List PS) : Prop := ∀ h ∈ f, h.Nodup

theorem put_nd (nh : h.Nodup) (nd : RowsND hs) : RowsND (putMin hs h) := by
  unfold putMin
  split
  · exact nd
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact nh
    · exact nd _ (List.mem_filter.mp hg).1

theorem projected_nd (nd : TableND d) (u : PS) : RowsND (projected d u) := by
  unfold projected
  apply fold_keep (P := RowsND) (by simp [RowsND])
  intro fs b _ prev
  apply fold_keep (P := RowsND) prev
  intro gs h hh
  exact put_nd ((nd b h hh).sublist List.filter_sublist)

theorem projected_row (row : Row d b h) (hb : b ∈ parts u) :
    Refined (projected d u) (diff h u) := by
  unfold projected
  apply fold_hit (P := fun f => Refined f (diff h u)) hb
  · intro init
    apply fold_hit (P := fun f => Refined f (diff h u)) (show h ∈ d.getD b [] from row)
    · exact fun f => put_new f _
    · exact fun _ g => put_keep (diff g u)
  · intro f a prev
    exact fold_keep (P := fun f => Refined f (diff h u)) prev
      (fun _ g _ => put_keep (diff g u))

theorem projected_root (good : Good t (m+1)) (src : ∀ r ∈ rs, Root t r) (hr : r ∈ rs) :
    Refined (projected (roots t m) (carrier rs)) (diff r.2 (carrier rs)) :=
  projected_row (root_row good (src r hr))
    (subset_parts (carrier_sorted rs) (root_sorted good (src r hr)) (carrier_part hr))

end LB.Back
