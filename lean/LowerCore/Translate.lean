import LowerCore.Monotone
import LowerCore.PointFacts

namespace LB
open EV
variable {ix : Index} {c : Goal} {x w y a : PS} {p : Pt}

theorem tr_tr (a : PS) (z q : Pt) : tr (tr a z) q = tr a (plus z q) := by
  simp [tr, Function.comp_def, plus, Int.add_assoc]

theorem shift_sep (h : Sep x w) (z : Pt) : Sep (tr x z) (tr w z) :=
  fun _ hp hw => h (mem_tr.mp hp) (mem_tr.mp hw)

theorem unshift_sep (h : Sep x w) (z : Pt) : Sep (untr x z) (untr w z) :=
  fun _ hp hw => h (mem_untr.mp hp) (mem_untr.mp hw)

theorem reply_shift (h : Reply x w y) (z : Pt) : Reply (tr x z) (tr w z) (tr y z) := by
  rcases h with rfl | ⟨p,hp,hw,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨plus p z, by simpa, by simpa, rfl⟩

theorem active_iff {α : Type} {r : Std.HashMap PS (List α)} {f : Pt → α → α} {e : α} :
    e ∈ active r f x ↔ ∃ b ∈ parts x, b ≠ [] ∧ ∃ h ∈ r.getD (norm b) [], f (anchor b) h = e := by
  simp only [active, List.mem_flatMap]
  apply exists_congr; intro b; apply and_congr_right; intro _
  by_cases hb : b = [] <;> simp [hb]

theorem active_key {α : Type} {r : Std.HashMap PS (List α)} {b : PS} {e : α}
    (h : e ∈ r.getD b []) : b ∈ r.keys := by
  apply Std.HashMap.mem_keys.mpr
  apply Classical.byContradiction; intro hn
  rw [Std.HashMap.getD_eq_fallback hn] at h
  contradiction

theorem active_tr {α : Type} (r : Std.HashMap PS (List α)) (f : Pt → α → α)
    (hf : ∀ z q e, f (plus z q) e = f q (f z e)) (x : PS) (z : Pt) (e : α) :
    e ∈ active r f (tr x z) ↔ ∃ l ∈ active r f x, f z l = e := by
  constructor
  · intro he
    obtain ⟨b,hb,ne,h,hh,rfl⟩ := active_iff.mp he
    have eq : b = tr (untr b z) z := by simp
    generalize untr b z = a at eq
    subst b
    have ha : a ≠ [] := fun h => ne (by rw [h]; rfl)
    have subl := (mem_parts.mp hb).map (minus · z)
    change (untr (tr a z) z).Sublist (untr (tr x z) z) at subl
    simp only [untr_tr] at subl
    rw [norm_tr] at hh
    exact ⟨_, active_iff.mpr ⟨a,mem_parts.mpr subl,ha,h,hh,rfl⟩,
      by rw [anchor_tr ha, hf]⟩
  · rintro ⟨l,hl,rfl⟩
    obtain ⟨b,hb,ne,h,hh,rfl⟩ := active_iff.mp hl
    refine active_iff.mpr ⟨tr b z,mem_parts.mpr ((mem_parts.mp hb).map _),?_,h,?_,?_⟩
    · simpa [tr] using ne
    · rwa [norm_tr]
    · rw [anchor_tr ne, hf]

private theorem active_top_tr (t : ReqTable) (x : PS) (z : Pt) (h : PS) :
    h ∈ active t (fun a b => tr b a) (tr x z) ↔ ∃ l ∈ active t (fun a b => tr b a) x, tr l z = h :=
  active_tr t (fun a b => tr b a) (fun a b e => (tr_tr e a b).symm) x z h
private theorem active_prev_tr (t : Table) (x : PS) (z : Pt) (e : Link Node) :
    e ∈ active t shiftLink (tr x z) ↔ ∃ l ∈ active t shiftLink x, shiftLink z l = e :=
  active_tr t shiftLink (by intros; simp [shiftLink, plus, Int.add_assoc]) x z e

theorem scope_tr {x : PS} (ix : Index) (z : Pt) (p : Pt) :
    plus p z ∈ (makeNode ix (tr x z)).scope ↔ p ∈ (makeNode ix x).scope := by
  cases ix with
  | top t =>
    simp only [makeNode, Node.scope, mem_scopeOf, active_top_tr, mem_tr, minus_plus]
    apply and_congr_left; intro _
    constructor
    · rintro ⟨_, ⟨a,ha,rfl⟩,hp⟩; exact ⟨a,ha,by simpa using hp⟩
    · rintro ⟨a,ha,hp⟩; exact ⟨_, ⟨a,ha,rfl⟩,by simpa⟩
  | prev t =>
    simp only [makeNode, Node.scope, mem_scopeOf, List.mem_map, active_prev_tr, mem_tr, minus_plus]
    have hd (e : Link Node) : plus p z ∈ domain (shiftLink z e) ↔ p ∈ domain e := by
      simp only [domain, shiftLink, ← tr_tr, List.mem_cons, mem_tr, minus_plus, plus_eq_plus]
    apply and_congr_left; intro _
    constructor
    · rintro ⟨_,⟨_,⟨e,he,rfl⟩,rfl⟩,hp⟩; exact ⟨_,⟨e,he,rfl⟩,(hd _).mp hp⟩
    · rintro ⟨_,⟨e,he,rfl⟩,hp⟩; exact ⟨_,⟨_,⟨e,he,rfl⟩,rfl⟩,(hd _).mpr hp⟩

theorem post_tr (h : Post ix c x w) (z : Pt) : Post ix c (tr x z) (tr w z) := by
  cases ix with
  | top t =>
    intro a ha
    obtain ⟨b,hb,rfl⟩ := (active_top_tr t x z a).mp ha
    obtain ⟨q,hq,hw⟩ := h b hb
    exact ⟨plus q z,by simpa,by simpa⟩
  | prev t =>
    intro e he
    obtain ⟨l,hl,rfl⟩ := (active_prev_tr t x z e).mp he
    rcases h l hl with a | a
    · exact Or.inl (by simpa [shiftLink])
    · have eq : untr (tr w z) (plus l.offset z) = untr w l.offset := by
        simp [tr, untr, plus, minus, Function.comp_def]; intros; omega
      exact Or.inr (by simpa only [shiftLink, eq])

theorem can_tr (sep : Sep x w) (h : Can ix c x w) (z : Pt) :
    Can ix c (tr x z) (tr w z) := by
  unfold Can at h ⊢
  rw [sep_diff sep] at h
  rw [sep_diff (shift_sep sep z)]
  obtain ⟨y,hy,hs⟩ := h
  refine ⟨_,reply_shift hy z,?_⟩
  simpa only [tr, List.map_append] using post_tr hs z

end LB
