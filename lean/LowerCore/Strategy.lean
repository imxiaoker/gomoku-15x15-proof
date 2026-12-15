import LowerCore.LocalStep

/-! F_j = 0 给出 S_j。d 是从当前白着到最后一层之间尚需处理的黑着数。 -/
namespace LB
open EV

variable {j d : Nat} {t : ReqTable} {ix : Index} {c : Goal} {rs : Records} {x w : PS}

def S (t : ReqTable) : Nat → Goal
  | 0 => fun x w => ∃ y, Reply x w y ∧ Holds t x (y ++ w)
  | d+1 => fun x w => ∃ y, Reply x w y ∧
      ∀ p, p ∉ x → p ∉ y ++ w → S t d (p::x) (y ++ w)

inductive Chain (t : ReqTable) : Nat → Nat → Index → Goal → Prop
  | top (j : Nat) (good : Good t j) : Chain t 0 j (leafIndex t) emptyGoal
  | step {d j : Nat} {ix : Index} {c : Goal} {rs : Records} (prev : Chain t d (j+1) ix c)
      (complete : Complete (j+1) ix c rs) (shape : Shaped rs) :
      Chain t (d+1) j (parentIndex rs) (Can ix c)

theorem reply_sort {y : PS} : Reply (sortPts x) w y ↔ Reply x w y := by
  simp [Reply]

theorem leaf_holds (good : Good t j)
    (post : Post (leafIndex t) emptyGoal (sortPts x) w) : Holds t x w := by
  intro a h z row hs
  obtain ⟨len,_,sa,ha,_⟩ := good _ _ row
  have ne : a ≠ [] := List.length_pos_iff.mp (by omega)
  have he : anchor (tr a z) = z := by rw [anchor_tr ne, ha, O_plus]
  apply post
  refine active_iff.mpr ⟨tr a z, subset_parts (sortPts_sortPts _)
    (by rw [sortPts_tr,sa]) (fun _ hp => mem_sortPts.mpr (hs hp)),by simpa [tr] using ne,
    h,?_,?_⟩
  · rw [norm_tr, norm, ha, untr_O]; exact row
  · rw [he]

theorem can_implies_S (hc : Chain t d j ix c) (len : x.length ≤ j) (sep : Sep x w)
    (can : Can ix c (sortPts x) w) : S t d x w := by
  induction hc generalizing x w with
  | top j good =>
    unfold Can at can
    rw [sep_diff (sep_sort sep)] at can
    obtain ⟨y,hy,post⟩ := can
    exact ⟨y,reply_sort.mp hy,leaf_holds good post⟩
  | step prev complete shape ih =>
    unfold Can at can
    rw [sep_diff (sep_sort sep)] at can
    obtain ⟨y,hy,post⟩ := can
    have rep := reply_sort.mp hy
    have sy := reply_sep sep rep
    refine ⟨y,rep,fun p _ hp => ih (by simp only [List.length_cons]; omega)
      (sep_cons sy hp) (local_step complete shape len sy hp post)⟩

end LB
