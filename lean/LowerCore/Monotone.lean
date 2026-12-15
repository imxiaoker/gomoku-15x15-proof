import LowerCore.TestSemantics

/-! 论文 §6.3。只比较依赖域中的白子。若原应点已经是白子，改用弃权。 -/
namespace LB
open EV

namespace EV

theorem makeNode_black (ix : Index) (x : PS) : (makeNode ix x).black = x := by
  cases ix <;> rfl

theorem mem_scopeOf {p : Pt} {x : PS} {ds : List PS} :
    p ∈ scopeOf x ds ↔ (∃ d ∈ ds, p ∈ d) ∧ p ∉ x := by
  simp [scopeOf, diff, sortPts]

def linkTable (rs : Records) : Table :=
  rs.foldl (fun r n => n.black.foldl (addLink n) r) ∅

-- 取回一行时，子节点、被删点和所用的位移都来自同一条记录。
private def Trace (rs : Records) (t : Table) : Prop :=
  ∀ k e, e ∈ t.getD k [] →
    ∃ n ∈ rs, ∃ p ∈ n.black, norm (n.black.erase p) = k ∧
      e = ⟨minus p (anchor (n.black.erase p)), minus O (anchor (n.black.erase p)), n⟩

private theorem trace_table (rs : Records) : Trace rs (linkTable rs) := by
  unfold linkTable
  refine List.foldlRecOn (motive := Trace rs) _ _ ?_ ?_
  · intro k e he
    simp at he
  · intro t ht n hn
    refine List.foldlRecOn (motive := Trace rs) _ _ ht ?_
    intro u hu p hp k e he
    simp only [addLink, Std.HashMap.getD_insert, beq_iff_eq] at he
    split at he
    · rename_i h
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨n, hn, p, hp, h, rfl⟩
      · rw [h] at he
        exact hu k e he
    · exact hu k e he

theorem link_origin {rs : Records} {x : PS} {e : Link Node}
    (he : e ∈ active (linkTable rs) shiftLink x) :
    ∃ n ∈ rs, ∃ p ∈ n.black, ∃ b ∈ parts x, norm (n.black.erase p) = norm b ∧
      e = shiftLink (anchor b)
        ⟨minus p (anchor (n.black.erase p)), minus O (anchor (n.black.erase p)), n⟩ := by
  obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp he
  split at he
  · contradiction
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp he
  obtain ⟨n, hn, p, hp, hk, rfl⟩ := trace_table rs _ _ hl
  exact ⟨n, hn, p, hp, b, hb, hk, rfl⟩

theorem active_child {rs : Records} {x : PS} {e : Link Node}
    (he : e ∈ active (linkTable rs) shiftLink x) : e.child ∈ rs := by
  obtain ⟨n, hn, _, _, _, _, _, rfl⟩ := link_origin he
  exact hn

end EV

theorem passed_mon {c : Goal} {e : Link Node}
    (hm : MonOn e.child.scope (c e.child.black)) : MonOn (domain e) (Passed c e) := by
  intro w v h hw
  rcases hw with hg | hc
  · exact Or.inl (h _ List.mem_cons_self hg)
  · refine Or.inr (hm _ _ ?_ hc)
    intro p hp hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    have hq' : q ∈ domain e := by
      apply List.mem_cons_of_mem
      refine List.mem_map.mpr ⟨_, hp, ?_⟩
      simp [plus, minus]
    exact List.mem_map.mpr ⟨q, h _ hq' hq, rfl⟩

private theorem can_of_post_mon {ix : Index} {c : Goal} {x : PS} {ds : List PS}
    (hm : MonOn ds.flatten (Post ix c x)) :
    MonOn (scopeOf x ds) (Can ix c x) := by
  intro w v h hw
  obtain ⟨y, hy, hp⟩ := hw
  obtain ⟨z, hz, hs⟩ : ∃ z, Reply x (diff v x) z ∧ y ⊆ z ++ diff v x := by
    rcases hy with rfl | ⟨p, hx, _, rfl⟩
    · exact ⟨[], Or.inl rfl, List.nil_subset _⟩
    · by_cases hv : p ∈ diff v x
      · exact ⟨[], Or.inl rfl, by simpa using hv⟩
      · exact ⟨[p], Or.inr ⟨p, hx, hv, rfl⟩, by simp⟩
  refine ⟨z, hz, hm _ _ ?_ hp⟩
  intro p hd hw
  rcases List.mem_append.mp hw with hy | hw
  · exact hs hy
  · have hw' : p ∈ w ∧ p ∉ x := by simpa [diff] using hw
    have hv := h p (mem_scopeOf.mpr ⟨List.mem_flatten.mp hd, hw'.2⟩) hw'.1
    exact List.mem_append.mpr (Or.inr (by simpa [diff] using And.intro hv hw'.2))

theorem Model.can_mon {d : Nat} {ix : Index} {c : Goal} (model : Model d ix c) (x : PS) :
    MonOn (makeNode ix x).scope (Can ix c x) := by
  induction model generalizing x with
  | top t =>
    refine can_of_post_mon (ds := active t (fun a h => tr h a) x) ?_
    intro w v h hp a ha
    obtain ⟨p, hpa, hpw⟩ := hp a ha
    exact ⟨p, hpa, h _ (List.mem_flatten.mpr ⟨a, ha, hpa⟩) hpw⟩
  | next rs _ exactNodes ih =>
    refine can_of_post_mon (ds := (active (linkTable rs) shiftLink x).map domain) ?_
    intro w v h hp e he
    have child := ih e.child.black
    rw [exactNodes _ (active_child he)] at child
    refine passed_mon child w v ?_ (hp e he)
    intro p hd
    exact h _ (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, hd⟩)

theorem Model.child_mon {d : Nat} {t : Table} {c : Goal} (model : Model d (.prev t) c)
    {x : PS} {e : Link Node} (he : e ∈ active t shiftLink x) :
    MonOn e.child.scope (c e.child.black) := by
  cases model with
  | next _ prev exactNodes =>
    have h := prev.can_mon e.child.black
    rw [exactNodes _ (active_child he)] at h
    exact h

end LB
