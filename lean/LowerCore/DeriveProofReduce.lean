import LowerCore.Backward
import LowerCore.Derive

/-! 要求族的单向覆盖。删去较大的白集和被较小黑支撑蕴含的行。 -/
namespace LB
open ReqBuild

namespace Back

theorem fold_keep {α β : Type} {f : β → α → β} {s : β} {xs : List α}
    {P : β → Prop} (init : P s) (next : ∀ t a, a ∈ xs → P t → P (f t a)) :
    P (xs.foldl f s) := by
  induction xs generalizing s with
  | nil => exact init
  | cons a xs ih =>
    exact ih (next _ _ (by simp) init) (fun t b hb => next t b (by simp [hb]))

theorem fold_hit {α β : Type} {f : β → α → β} {s : β} {xs : List α}
    {P : β → Prop} {a : α} (ha : a ∈ xs) (hit : ∀ t, P (f t a))
    (keep : ∀ t b, P t → P (f t b)) : P (xs.foldl f s) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp ha
  rw [List.foldl_append, List.foldl_cons]
  exact fold_keep (hit _) (fun t b _ => keep t b)

variable {t : ReqTable} {a b h g : PS} {hs : List PS} {cap : Nat}

def Refined (hs : List PS) (h : PS) : Prop := ∃ v ∈ hs, v ⊆ h

theorem put_new (hs : List PS) (h : PS) : Refined (putMin hs h) h := by
  unfold putMin
  split
  · rename_i e
    obtain ⟨g, hg, subg⟩ := List.any_eq_true.mp e
    exact ⟨g, hg, sub_eq_true.mp subg⟩
  · exact ⟨h, by simp, .refl _⟩

theorem put_keep (v : PS) (hh : Refined hs h) : Refined (putMin hs v) h := by
  unfold putMin
  split
  · exact hh
  · obtain ⟨g, hg, gh⟩ := hh
    by_cases s : sub v g = true
    · exact ⟨v, by simp, (sub_eq_true.mp s).trans gh⟩
    · exact ⟨g, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hg, by simp [s]⟩), gh⟩

theorem minimize (hh : h ∈ hs) : Refined (hs.foldl putMin []) h :=
  fold_hit (P := fun s => Refined s h) hh (fun s => put_new s h) (fun _ v => put_keep v)

theorem composition {z : Pt} (cov : Cover t b g) (ba : tr b z ⊆ a)
    (gh : diff (tr g z) a ⊆ h) : Cover t a h := by
  obtain ⟨u, v, d, row, ub, vg⟩ := cov
  refine ⟨u, v, plus d z, row, ?_, ?_⟩
  · rw [tr_comp]
    exact (tr_sub ub z).trans ba
  · rw [tr_comp]
    intro q hq
    obtain ⟨qv, qa⟩ := mem_diff.mp hq
    exact gh (mem_diff.mpr ⟨mem_tr.mpr (vg (mem_diff.mpr
      ⟨mem_tr.mp qv, fun qb => qa (ba (mem_tr.mpr qb))⟩)), qa⟩)

theorem trim_covers (t : ReqTable) (a : PS) (hh : h ∈ hs) :
    Cover t a h ∨ h ∈ trim t a hs := by
  unfold trim
  apply fold_keep (P := fun s => Cover t a h ∨ h ∈ s) (.inr hh)
  intro rs b hb prev
  split
  · exact prev
  · apply fold_keep (P := fun s => Cover t a h ∨ h ∈ s) prev
    intro gs g hg before
    rcases before with cov | hgs
    · exact .inl cov
    by_cases rm : sub (diff (tr g (anchor b)) a) h = true
    · exact .inl ⟨norm b, g, anchor b, hg,
        by rw [tr_norm]; exact (mem_parts.mp hb).subset, sub_eq_true.mp rm⟩
    · exact .inr (List.mem_filter.mpr ⟨hgs, by simp [rm]⟩)

theorem reduceBucket_keeps (b : PS) (hs : List PS) (cov : Cover t a h) :
    Cover (reduceBucket t b hs) a h := by
  obtain ⟨u, v, z, row, ua, vh⟩ := cov
  refine ⟨u, v, z, ?_, ua, vh⟩
  simp only [reduceBucket]
  split
  · exact row
  · unfold Row
    rw [Std.HashMap.getD_insert]
    split
    · rename_i eq
      rw [eq_of_beq eq]
      exact List.mem_append_right _ row
    · exact row

theorem reduceBucket_covers (t : ReqTable) (a : PS) (hh : h ∈ hs) :
    Cover (reduceBucket t a hs) a h := by
  rcases trim_covers t a hh with cov | retained
  · exact reduceBucket_keeps _ _ cov
  obtain ⟨g, hg, gh⟩ := minimize retained
  refine ⟨a, g, O, ?_, by simp, ?_⟩
  · unfold reduceBucket Row
    simp only [List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hg), Bool.false_eq_true,
      ite_false, Std.HashMap.getD_insert_self]
    exact List.mem_append_left _ hg
  · rw [tr_O]
    exact fun _ hq => gh (mem_diff.mp hq).1

theorem reduce_cover (row : Row t a h) (len : a.length ≤ cap) :
    Cover (reduceReq t cap) a h := by
  obtain ⟨hs, eh, hh⟩ := row_iff.mp row
  unfold reduceReq
  apply fold_hit (P := fun s => Cover s a h)
    (List.mem_range.mpr (Nat.lt_succ_of_le len))
  · intro s
    rw [Std.HashMap.fold_eq_foldl_toList]
    apply fold_hit (P := fun s => Cover s a h) eh
    · intro u
      simp only [beq_self_eq_true, ite_true]
      exact reduceBucket_covers u a hh
    · intro u e cov
      split
      · exact reduceBucket_keeps _ _ cov
      · exact cov
  · intro s n cov
    rw [Std.HashMap.fold_eq_foldl_toList]
    apply fold_keep (P := fun s => Cover s a h) cov
    intro u e _ prev
    split
    · exact reduceBucket_keeps _ _ prev
    · exact prev

end Back

theorem reduce_sound {t : ReqTable} {cap : Nat} {x w : PS} (good : Good t cap)
    (sep : Sep x w) (holds : Holds (reduceReq t cap) x w) : Holds t x w := by
  intro a h z row act
  exact Back.hits_of_cover sep holds (Back.reduce_cover row (good a h row).2.1) act

end LB
