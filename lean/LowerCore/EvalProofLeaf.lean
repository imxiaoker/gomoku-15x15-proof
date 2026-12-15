import LowerCore.EvalProofBits

/-! 顶层求值。没有未命中行时可弃权，否则公共空点恰为可行的白着。 -/
namespace LB.EV

theorem Scan.missed {α : Type} {ok : α → Prop} {code : α → Nat} {rs : List α}
    {out : Option Nat} (hs : Scan ok code rs none out) (h : out ≠ none) :
    ∃ r ∈ rs, ¬ok r := by
  apply Classical.byContradiction
  intro he
  exact h (hs.empty.mpr ⟨rfl, fun r hr => Classical.byContradiction fun hn => he ⟨r, hr, hn⟩⟩)

private theorem leaf_scan {x w : PS} {hs : List PS} (hw : Sep x w)
    (rs : List PS) (sub : rs ⊆ hs) (acc : Option Nat) :
    let t := bits (scopeOf x hs)
    Scan (fun h => Hits h w) (mask t) rs acc
      (leafCommon (mask t w) (rs.map (mask t)) acc) := by
  induction rs generalizing acc with
  | nil => exact Scan.nil
  | cons h rs ih =>
    obtain ⟨hh, sub⟩ := List.cons_subset.mp sub
    dsimp only
    rw [List.map_cons, leafCommon]
    split
    · rename_i ok
      exact Scan.keep ((code_hits hw hh).mp (bne_iff_ne.mp ok)) (ih sub acc)
    · rename_i fail
      refine Scan.cut (fun hp => fail (bne_iff_ne.mpr ((code_hits hw hh).mpr hp))) ?_
      dsimp only
      split
      · rename_i hzero
        rw [beq_iff_eq] at hzero
        rw [hzero]
        exact Scan.zero
      · exact ih sub _

private theorem leaf_solution {x w : PS} {hs : List PS} {out : Option Nat}
    (scan : Scan (fun h => Hits h w) (mask (bits (scopeOf x hs))) hs none out) :
    out ≠ some 0 ↔ ∃ y, Reply x w y ∧ ∀ h ∈ hs, Hits h (y ++ w) := by
  constructor
  · intro hgood
    by_cases hnone : out = none
    · exact ⟨[], Or.inl rfl, (scan.empty.mp hnone).2⟩
    obtain ⟨h, hh, hmiss⟩ := scan.missed hnone
    obtain ⟨i, hi⟩ : ∃ i, Available out i := by
      cases out with
      | none => contradiction
      | some m =>
        have hn : m ≠ 0 := fun hm => hgood (congrArg some hm)
        exact ⟨_, (available_some _ _).mpr (Nat.testBit_log2 hn)⟩
    have hcommon := ((scan.atBit i).mp hi).2
    obtain ⟨p, hp, hpi⟩ := (bit_mask _ _ _).mp (hcommon h hh hmiss)
    have hx := (mem_scopeOf.mp (List.mem_of_getElem? hpi)).2
    have hw : p ∉ w := fun hw => hmiss ⟨p, hp, hw⟩
    refine ⟨[p], Or.inr ⟨p, hx, hw, rfl⟩, ?_⟩
    intro g hg
    by_cases ok : Hits g w
    · obtain ⟨q, hq, qw⟩ := ok
      exact ⟨q, hq, List.mem_cons_of_mem p qw⟩
    · obtain ⟨q, hq, hqi⟩ := (bit_mask _ _ _).mp (hcommon g hg ok)
      have eq := Option.some.inj (hpi.symm.trans hqi)
      exact ⟨p, eq.symm ▸ hq, List.mem_cons_self⟩
  · rintro ⟨y, hy, hp⟩ hzero
    obtain ⟨h, hh, hmiss⟩ := scan.missed (by simp [hzero])
    rcases hy with rfl | ⟨p, hx, _, rfl⟩
    · exact hmiss (hp h hh)
    have all : ∀ g ∈ hs, ¬ Hits g w → p ∈ g := by
      intro g hg hm
      obtain ⟨q, hq, hw⟩ := hp g hg
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hq
      · exact False.elim (hm ⟨q, hq, hw⟩)
    have hd : p ∈ scopeOf x hs := mem_scopeOf.mpr ⟨⟨h, hh, all h hh hmiss⟩, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hd
    have hav := (scan.atBit i).mpr ⟨available_none _, fun g hg hm =>
      (bit_mask _ _ _).mpr ⟨p, all g hg hm, hi⟩⟩
    simp [hzero] at hav

theorem eval_leaf (t : ReqTable) {x w : PS} (hw : Sep x w) (cache : Cache) :
    (eval 0 (makeNode (leafIndex t) x) w cache).1 = false ↔
      Can (leafIndex t) emptyGoal x w := by
  let hs := active t (fun a h => tr h a) x
  have scan := leaf_scan (hs := hs) hw hs (fun _ h => h) none
  unfold Can
  rw [sep_diff hw]
  simp only [eval, makeNode, leafIndex, beq_eq_false_iff_ne]
  exact leaf_solution scan

theorem passed_leaf (t : ReqTable) {x w : PS} (hw : Sep x w) (cache : Cache) :
    (allPass 0 (makeNode (leafIndex t) x) w cache).1 = true ↔
      Post (leafIndex t) emptyGoal x w := by
  simp only [allPass, makeNode, leafIndex, List.all_eq_true, List.forall_mem_map, bne_iff_ne,
    Post]
  exact forall_congr' fun _ => forall_congr' fun hh => code_hits hw hh

end LB.EV
