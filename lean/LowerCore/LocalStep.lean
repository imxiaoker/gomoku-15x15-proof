import LowerCore.Local
import LowerCore.Accumulate

namespace LB
open EV

def Complete (j : Nat) (ix : Index) (c : Goal) (rs : Records) : Prop :=
  ∀ x w, sortPts x = x → x.length ≤ j → Sep x w → ¬ Can ix c x w →
    ∃ n ∈ rs, ∃ z, tr n.black z ⊆ x ∧ ¬ Can ix c n.black (untr w z)

def Shaped (rs : Records) : Prop :=
  ∀ n ∈ rs, 2 ≤ n.black.length ∧ sortPts n.black = n.black

private def linked (n : Node) (p : Pt) (t : Table) : Prop :=
  let a := anchor (n.black.erase p)
  (⟨minus p a,minus O a,n⟩ : Link Node) ∈ t.getD (norm (n.black.erase p)) []

private theorem add_keep (n : Node) (p : Pt) (m : Node) (t : Table) (q : Pt) :
    linked n p t → linked n p (addLink m t q) := by
  simp only [linked, addLink, Std.HashMap.getD_insert, beq_iff_eq]
  intro h
  split
  · rename_i he; rw [he]; exact List.mem_cons_of_mem _ h
  · exact h

private theorem linked_all {n : Node} {p : Pt} {rs : Records} (hn : n ∈ rs) (hp : p ∈ n.black) :
    linked n p (linkTable rs) := by
  unfold linkTable
  refine gain_fold (linked n p) _ rs (fun t m => keep_fold _ _ _ (add_keep n p m))
    hn (fun t => gain_fold _ _ _ (add_keep n p n) hp ?_ t) _
  intro t; simp [linked, addLink]

theorem link_active {n : Node} {p z : Pt} {rs : Records} {x : PS}
    (shape : Shaped rs) (hn : n ∈ rs) (hp : p ∈ n.black)
    (sub : tr (n.black.erase p) z ⊆ sortPts x) :
    (⟨plus p z,z,n⟩ : Link Node) ∈ active (linkTable rs) shiftLink (sortPts x) := by
  have ne : n.black.erase p ≠ [] := by
    rw [← List.length_pos_iff, List.length_erase_of_mem hp]
    have := (shape n hn).1; omega
  have se : sortPts (n.black.erase p) = n.black.erase p :=
    sortPts_sublist (shape n hn).2 List.erase_sublist
  refine active_iff.mpr ⟨_,subset_parts (sortPts_sortPts x) (by rw [sortPts_tr,se]) sub,
    by simpa [tr] using ne,?_⟩
  rw [norm_tr,anchor_tr ne]
  refine ⟨_,linked_all hn hp,?_⟩
  simp [shiftLink,minus,plus,O,Prod.ext_iff] <;> omega

theorem sep_cons {x w : PS} {p : Pt} (s : Sep x w) (h : p ∉ w) : Sep (p::x) w := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h
  · exact s hq

theorem sep_sort {x w : PS} (s : Sep x w) : Sep (sortPts x) w :=
  fun _ h => s (mem_sortPts.mp h)

theorem sort_length (x : PS) : (sortPts x).length ≤ x.length :=
  (sortPts_nodup _).length_le_of_subset (fun _ h => mem_sortPts.mp h)

/-- 只用正向。新手不在记录里时任选记录的一点作为缺口，绝不另取空点。 -/
theorem local_step {j : Nat} {ix : Index} {c : Goal} {rs : Records} {x w : PS} {p : Pt}
    (complete : Complete (j+1) ix c rs) (shape : Shaped rs)
    (len : x.length ≤ j) (sep : Sep x w) (hp : p ∉ w)
    (post : Post (parentIndex rs) (Can ix c) (sortPts x) w) :
    Can ix c (sortPts (p::x)) w := by
  apply Classical.byContradiction; intro bad
  have sz := sort_length (p::x)
  rw [List.length_cons] at sz
  obtain ⟨n,hn,z,ht,hbad⟩ :=
    complete _ _ (sortPts_sortPts _) (by omega) (sep_sort (sep_cons sep hp)) bad
  have sub (a : Pt) (h : a ∈ n.black) : plus a z = p ∨ plus a z ∈ x :=
    List.mem_cons.mp (mem_sortPts.mp (ht (mem_tr.mpr (by simpa))))
  obtain ⟨q,hq,pick⟩ : ∃ q ∈ n.black, ∀ a ∈ n.black, plus a z = p → a = q := by
    by_cases hv : minus p z ∈ n.black
    · exact ⟨_,hv,fun a _ eq => by rw [← eq,minus_plus]⟩
    have hl := (shape n hn).1
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil n.black (List.length_pos_iff.mp (by omega))
    exact ⟨q,hq,fun a ha he => False.elim (hv (by rw [← he,minus_plus]; assumption))⟩
  have hs : tr (n.black.erase q) z ⊆ sortPts x := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hne,hb⟩ := (sorted_nd (shape n hn).2).mem_erase_iff.mp hb
    exact mem_sortPts.mpr ((sub _ hb).resolve_left (fun h => hne (pick b hb h)))
  have hl := post _ (link_active shape hn hq hs)
  rcases hl with hg | hg
  · exact sep_cons sep hp (List.mem_cons.mpr (sub q hq)) hg
  · exact hbad hg

end LB
