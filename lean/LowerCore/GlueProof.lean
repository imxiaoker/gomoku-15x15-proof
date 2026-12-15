import LowerCore.GlueArray
import LowerCore.LocalStep

/-! 支撑并的生成完备性。固定新黑点时容许空交，按平移归一时用 2s > j 排除空交。 -/
namespace LB
open EV
namespace Glue
variable {cap : Nat} {bs : List PS} {rooted : Bool} {b q a u : PS} {p : Pt}

theorem sorted_diff (hb : sortPts b = b) (a : PS) : sortPts (diff b a) = diff b a :=
  sortPts_sublist hb List.filter_sublist

theorem sorted_union (b q : PS) : sortPts (union b q) = union b q := sortPts_sortPts _

theorem sort_length_eq (h : a.Nodup) : (sortPts a).length = a.length :=
  ((List.perm_ext_iff_of_nodup (sortPts_nodup _) h).mpr (fun _ => mem_sortPts)).length_eq

theorem union_length (hq : sortPts q = q) (hb : sortPts b = b) :
    (union q b).length = (diff b q).length + q.length := by
  have he : union q b = sortPts (diff b q ++ q) := by
    apply sortPts_eq
    intro p; simp only [List.mem_append,mem_diff]; grind
  have nd : (diff b q ++ q).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨sorted_nd (sorted_diff hb _), sorted_nd hq, ?_⟩
    intro p hp z hz e; subst z; exact (mem_diff.mp hp).2 hz
  rw [he,sort_length_eq nd,List.length_append]

theorem split_length (b q : PS) :
    (diff b q).length + (inter b q).length = b.length := by
  unfold diff inter
  induction b with
  | nil => rfl
  | cons p ps ih =>
    cases h : q.contains p <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

theorem union_tr (a b : PS) (z : Pt) : union (tr a z) (tr b z) = tr (union a b) z := by
  unfold union
  rw [← sortPts_tr]
  simp only [tr,List.map_append]

theorem diff_tr (a b : PS) (z : Pt) : diff (tr a z) (tr b z) = tr (diff a b) z := by
  unfold diff
  change (a.map (plus · z)).filter _ = _
  rw [List.filter_map]
  unfold tr
  congr 1
  apply List.filter_congr
  intro p _
  simp only [Function.comp_apply]
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem, List.contains_iff_mem]
  exact mem_tr.trans (by simp)

def offset (rooted : Bool) (a : PS) : Pt := minus O (basePt rooted a)

theorem rel_eq (rooted : Bool) (a : PS) : rel rooted a = tr a (offset rooted a) := by
  cases rooted
  · simp [rel,norm,untr,tr,offset,basePt,plus,minus,O]
    intros; omega
  · simp [rel,offset,basePt]

@[simp] theorem rel_length (rooted : Bool) (a : PS) : (rel rooted a).length = a.length := by
  simp [rel_eq]

theorem basis (ok : rooted = true ∨ a ≠ []) (q : PS) :
    basePt rooted (tr a (offset rooted q)) = plus (basePt rooted a) (offset rooted q) := by
  cases rooted
  · simp only [basePt, Bool.false_eq_true, ↓reduceIte]
    exact anchor_tr (ok.resolve_left (by decide)) _
  · simp [basePt,offset]

theorem rel_shift (rooted : Bool) (a q : PS) :
    rel rooted (tr a (offset rooted q)) = rel rooted a := by
  cases rooted <;> simp [rel,offset,basePt]

def ext (rooted : Bool) (b a : PS) := untr (diff b a) (basePt rooted a)

theorem ext_shift (ok : rooted = true ∨ a ≠ []) (b q : PS) :
    ext rooted (tr b (offset rooted q)) (tr a (offset rooted q)) = ext rooted b a := by
  rw [ext, diff_tr, basis ok, ext]
  simp [tr,untr,Function.comp_def,minus,plus]; intros; omega

private def Stored (rooted : Bool) (a b : PS) (s : Extensions) :=
  ext rooted b a ∈ s.getD (rel rooted a) []

private theorem keep (s : Extensions) (x : PS) :
    Stored rooted a b s → Stored rooted a b (extendKey rooted cap q s x) := by
  intro h; unfold extendKey
  split
  · simp only [Stored, Std.HashMap.getD_insert,beq_iff_eq]
    split
    · rename_i he; rw [he]; exact List.mem_cons_of_mem _ h
    · exact h
  · exact h

theorem stored (hb : b ∈ bs) (small : b.length < cap) (ha : a ∈ parts b)
    (ok : rooted = true ∨ a ≠ []) (proper : a.length < b.length)
    (fit : 2*b.length ≤ cap + a.length) :
    Stored rooted a b (bs.foldl (addBlocks rooted cap) {}) := by
  apply gain_fold (Stored rooted a b) _ _ _ hb
  · intro s
    simp only [addBlocks, small, ↓reduceIte]
    apply gain_fold (Stored rooted a b) _ _ keep ha
    intro v
    have good : (rooted || !a.isEmpty) = true := by simpa using ok
    simp [extendKey,Stored,ext,good,proper,fit]
  · intro s t h; unfold addBlocks; split
    · exact keep_fold _ _ _ keep h
    · exact h

theorem store_rel (hb : rel rooted b ∈ bs) (small : b.length < cap)
    (ha : a ∈ parts b) (ok : rooted = true ∨ a ≠ []) (proper : a.length < b.length)
    (fit : 2*b.length ≤ cap + a.length) :
    ext rooted b a ∈ (bs.foldl (addBlocks rooted cap) ({} : Extensions)).getD
      (rel rooted (tr a (offset rooted q))) [] := by
  rw [rel_eq] at hb
  have h := stored (rooted := rooted) hb (by simpa)
    (a := tr a (offset rooted b)) (mem_parts.mpr ((mem_parts.mp ha).map _))
    (by simpa [tr] using ok) (by simpa) (by simpa)
  unfold Stored at h
  rwa [ext_shift ok, rel_shift, ← rel_shift rooted a q] at h

theorem grow (prev : Generated rooted cap bs (rel rooted q))
    (mem : rel rooted b ∈ bs) (hb : sortPts b = b) (hq : sortPts q = q)
    (new : p ∈ b) (absent : p ∉ q) (big : b.length ≤ q.length)
    (fit : (union q b).length ≤ cap) (overlap : rooted = true ∨ cap < 2*b.length) :
    Generated rooted cap bs (rel rooted (union q b)) := by
  let a := inter b q
  have ha : sortPts a = a := sortPts_sublist hb List.filter_sublist
  have ab : a ∈ parts b := mem_parts.mpr List.filter_sublist
  have aq : a ∈ parts q := subset_parts hq ha fun _ h => (mem_inter.mp h).2
  have split : (diff b q).length + a.length = b.length := split_length b q
  have pos : 0 < (diff b q).length := List.length_pos_of_mem (mem_diff.mpr ⟨new,absent⟩)
  have len := union_length hq hb
  have fits : 2*b.length ≤ cap + a.length := by omega
  have ok : rooted = true ∨ a ≠ [] := overlap.imp_right fun _ =>
    List.length_pos_iff.mp (by omega)
  have row := store_rel (q := q) mem (by omega) ab ok (by omega) fits
  let s := offset rooted q
  have da : diff b a = diff b q := by
    rw [← sorted_diff hb a, ← sorted_diff hb q]
    apply sortPts_eq
    intro y; simp only [mem_diff, a, mem_inter]; grind
  have le : (ext rooted b a).length = (diff b q).length := by rw [ext,length_untr,da]
  have hsub : tr a s ∈ parts (rel rooted q) := by
    rw [rel_eq]; exact mem_parts.mpr ((mem_parts.mp aq).map _)
  have hu : union q (diff b q) = union q b := by
    apply sortPts_eq; intro r; simp only [List.mem_append,mem_diff]; grind
  have eq : tr (union q b) s =
      union (rel rooted q) (tr (ext rooted b a) (basePt rooted (tr a s))) := by
    rw [rel_eq, basis ok, ← tr_tr, ext, tr_untr, da, union_tr, hu]
  have g := Generated.step prev hsub row (by simp only [le,length_tr,rel_length]; omega)
    (by omega) (by simp only [le,rel_length]; omega) eq
    (by simp only [length_tr,rel_length,le]; omega)
  exact (rel_shift rooted (union q b) q) ▸ g

def Buildable (rooted : Bool) (cap : Nat) (bs : List PS) (u : PS) : Prop :=
  ∀ p ∈ u, ∃ b, sortPts b = b ∧ b ⊆ u ∧ p ∈ b ∧ rel rooted b ∈ bs ∧
    (rooted = true ∨ cap < 2*b.length)

private theorem complete_from (hu : sortPts u = u) (hlen : u.length ≤ cap)
    (hc : Buildable rooted cap bs u) (n : Nat) (q : PS) (hq : sortPts q = q)
    (sub : q ⊆ u) (g : Generated rooted cap bs (rel rooted q))
    (fuel : cap - q.length = n) : Generated rooted cap bs (rel rooted u) := by
  induction n using Nat.strongRecOn generalizing q with
  | ind n ih =>
    by_cases eq : q = u
    · rwa [eq] at g
    obtain ⟨p,hp,hq'⟩ : ∃ p ∈ u, p ∉ q := by
      apply Classical.byContradiction; intro hn
      apply eq
      rw [← hq,← hu]
      exact sortPts_eq fun a => ⟨fun h => sub h,fun h =>
        Classical.byContradiction fun h' => hn ⟨a,h,h'⟩⟩
    obtain ⟨b,hb,bu,pb,hmem,size⟩ := hc p hp
    have fit := Nat.le_trans ((sorted_nd hb).length_le_of_subset bu) hlen
    have su : union q b ⊆ u := fun _ h => (mem_union.mp h).elim (fun h => sub h) (fun h => bu h)
    have bound := Nat.le_trans ((sorted_nd (sorted_union q b)).length_le_of_subset su) hlen
    have delta := union_length hq hb
    have pos : 0 < (diff b q).length := List.length_pos_of_mem (mem_diff.mpr ⟨pb,hq'⟩)
    by_cases big : b.length ≤ q.length
    · exact ih _ (show cap - (union q b).length < n by omega) _ (sorted_union _ _) su
        (grow g hmem hb hq pb hq' big bound size) rfl
    · exact ih _ (show cap - b.length < n by omega) b hb bu
        (.base hmem (by simpa)) rfl

theorem generate (hu : sortPts u = u) (hne : u ≠ []) (hlen : u.length ≤ cap)
    (hc : Buildable rooted cap bs u) : Generated rooted cap bs (rel rooted u) := by
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨b,hb,bu,_,mem,_⟩ := hc p hp
  have fit := Nat.le_trans ((sorted_nd hb).length_le_of_subset bu) hlen
  exact complete_from hu hlen hc _ b hb bu (.base mem (by simpa)) rfl

end Glue
theorem glued_true {cap : Nat} {bs : List PS} {u : PS}
    (hu : sortPts u = u) (hne : u ≠ []) (hlen : u.length ≤ cap)
    (hc : ∀ p ∈ u, ∃ b ∈ bs, sortPts b = b ∧ b ⊆ u ∧ p ∈ b) :
    ∃ us ∈ (glued true cap bs).toList, u ∈ us := by
  have hb : Glue.Buildable true cap bs u := by
    intro p hp
    obtain ⟨b,mem,sb,sub,pb⟩ := hc p hp
    exact ⟨b,sb,sub,pb,mem,Or.inl rfl⟩
  exact (Glue.generate hu hne hlen hb).mem

theorem glued_false {cap : Nat} {bs : List PS} {u : PS}
    (hu : sortPts u = u) (hne : u ≠ []) (hlen : u.length ≤ cap)
    (hsize : ∀ b ∈ bs, cap < 2*b.length) (hc : BuiltFrom bs u) :
    ∃ us ∈ (glued false cap bs).toList, norm u ∈ us := by
  have hb : Glue.Buildable false cap bs u := by
    intro p hp
    obtain ⟨b,sb,sub,pb,mem⟩ := hc p hp
    exact ⟨b,sb,sub,pb,mem,Or.inr (by simpa using hsize _ mem)⟩
  exact (Glue.generate hu hne hlen hb).mem

end LB
