import LowerCore.Game
import LowerCore.PointFacts

/-! §6.2。白 m 后的要求怎样保证黑 m+1 后存在一个同时满足所有要求的白应。 -/
namespace LB

/-- 输出表中的某条平移实例蕴含 (a,h)。扣除的是目标支撑 a。 -/
def Cover (out : ReqTable) (a h : PS) : Prop :=
  ∃ b g z, Row out b g ∧ tr b z ⊆ a ∧ diff (tr g z) a ⊆ h

namespace Back

abbrev Pair := PS × PS

/-- 把新黑点移到原点，随后从黑支撑中删去该点。 -/
def Root (t : ReqTable) (r : Pair) : Prop :=
  ∃ a h q, Row t a h ∧ q ∈ a ∧ r = (untr (diff a [q]) q, untr h q)

def carrier (rs : List Pair) : PS := sortPts (rs.flatMap Prod.fst)
def whites (rs : List Pair) : PS := rs.flatMap Prod.snd

-- U ∪ ⋂(hᵢ ∖ U) = U ∪ ⋂hᵢ。只在非空子族上使用这个定义。
def support (rs : List Pair) : PS :=
  union (carrier rs) ((whites rs).filter fun q => rs.all fun r => r.2.contains q)

-- {0} ∪ (V ∖ I) = {0} ∪ ((⋃hᵢ) ∖ Z)。
def guards (rs : List Pair) : PS := O :: diff (whites rs) (support rs)

def CoversStep (out t : ReqTable) (m : Nat) : Prop :=
  (∀ a h, Row t a h → a.length ≤ m → Cover out a h) ∧
  ∀ rs : List Pair, rs ≠ [] → (∀ r ∈ rs, Root t r) →
    (support rs).length ≤ m → Cover out (support rs) (guards rs)

variable {t out : ReqTable} {m : Nat} {x w a h : PS} {p q z : Pt} {rs : List Pair}

theorem row_iff : Row t a h ↔ ∃ hs, (a,hs) ∈ t.toList ∧ h ∈ hs := by
  unfold Row
  simp only [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.mem_toList_iff_getElem?_eq_some]
  cases t[a]? <;> simp

theorem mem_carrier : q ∈ carrier rs ↔ ∃ r ∈ rs, q ∈ r.1 := by
  simp [carrier]

theorem mem_whites : q ∈ whites rs ↔ ∃ r ∈ rs, q ∈ r.2 := by
  simp [whites]

theorem mem_support (ne : rs ≠ []) :
    q ∈ support rs ↔ q ∈ carrier rs ∨ (∀ r ∈ rs, q ∈ r.2) := by
  simp only [support, mem_union, List.mem_filter, List.all_eq_true, List.contains_iff_mem]
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs ne
  exact or_congr Iff.rfl ⟨And.right, fun all => ⟨mem_whites.mpr ⟨r, hr, all r hr⟩, all⟩⟩

theorem tr_comp (a : PS) (z p : Pt) : tr a (plus z p) = tr (tr a z) p := by
  simp [tr, List.map_map, Function.comp_def, plus, Int.add_assoc]

theorem tr_sub {a b : PS} (hs : a ⊆ b) (p : Pt) : tr a p ⊆ tr b p := by
  intro q hq
  exact mem_tr.mpr (hs (mem_tr.mp hq))

theorem back_sub (ha : tr a z ⊆ x) : a ⊆ untr x z := by
  intro q hq
  exact mem_untr.mpr (ha (by simpa using hq : plus q z ∈ tr a z))

theorem hits_of_cover (sep : Sep x w) (holds : Holds out x w) (cov : Cover out a h)
    (act : tr a z ⊆ x) : Hits (tr h z) w := by
  obtain ⟨b, g, u, row, ba, gh⟩ := cov
  obtain ⟨q, qg, qw⟩ := holds b g (plus u z) row
    (by rw [tr_comp]; exact (tr_sub ba z).trans act)
  rw [tr_comp] at qg
  exact ⟨q, mem_tr.mpr (gh (mem_diff.mpr
    ⟨mem_tr.mp qg, fun qa => sep (act (mem_tr.mpr qa)) qw⟩)), qw⟩

theorem inherit (good : Good t (m+1)) (cov : CoversStep out t m)
    (len : x.length ≤ m) (sep : Sep x w) (holds : Holds out x w) : Holds t x w := by
  intro a h z row act
  have nd := sortPts_nodup a
  rw [(good a h row).2.2.1] at nd
  have bound := nd.length_le_of_subset (back_sub act)
  simp only [untr, List.length_map] at bound
  exact hits_of_cover sep holds (cov.1 a h row (Nat.le_trans bound len)) act

-- 有限表中每条要求只有 |a| 种选根方式。
def allRoots (t : ReqTable) : List Pair :=
  t.toList.flatMap fun e =>
    e.2.flatMap fun h => e.1.map fun q => (untr (diff e.1 [q]) q, untr h q)

theorem mem_allRoots {r : Pair} : r ∈ allRoots t ↔ Root t r := by
  simp only [allRoots, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨a, hs⟩, e, h, hh, q, hq, eq⟩
    exact ⟨a, h, q, row_iff.mpr ⟨hs, e, hh⟩, hq, eq.symm⟩
  · rintro ⟨a, h, q, row, hq, rfl⟩
    obtain ⟨hs, e, hh⟩ := row_iff.mp row
    exact ⟨(a, hs), e, h, hh, q, hq, rfl⟩

theorem root_excludes (good : Good t (m+1)) {r : Pair} (hr : Root t r) : O ∉ r.2 := by
  obtain ⟨a, h, q, row, hq, rfl⟩ := hr
  have e := (good a h row).2.2.2.2.1 hq
  simpa using e

theorem reanchor (a : PS) (z p : Pt) : tr (untr a (minus p z)) p = tr a z := by
  unfold tr untr
  rw [List.map_map]
  apply List.map_congr_left
  intro b _
  change plus (minus b (minus p z)) p = plus b z
  apply Prod.ext <;> simp only [plus, minus] <;> omega

def Bad (t : ReqTable) (x w : PS) (p : Pt) (r : Pair) : Prop :=
  Root t r ∧ tr r.1 p ⊆ x ∧ ¬ Hits (tr r.2 p) w

-- 若子行原先未激活，只有新黑着可使它激活。
theorem answer (old : Holds t x w) {y : PS}
    (hy : ∀ r, Bad t x w p r → Hits (tr r.2 p) (y ++ w)) :
    Holds t (p :: x) (y ++ w) := by
  intro a h z row act
  by_cases met : Hits (tr h z) w
  · obtain ⟨q, qh, qw⟩ := met
    exact ⟨q, qh, List.mem_append_right _ qw⟩
  have hp : p ∈ tr a z := by
    apply Classical.byContradiction
    intro absent
    exact met (old a h z row (fun q hq =>
      (List.mem_cons.mp (act hq)).resolve_left (fun eq => absent (eq ▸ hq))))
  have newly : tr (untr (diff a [minus p z]) (minus p z)) p ⊆ x := by
    rw [reanchor]
    intro q hq
    obtain ⟨ha, hn⟩ := mem_diff.mp (mem_tr.mp hq)
    exact (List.mem_cons.mp (act (mem_tr.mpr ha))).resolve_left
      (fun eq => hn (by rw [eq]; simp))
  rw [← reanchor h z p] at met ⊢
  exact hy (untr (diff a [minus p z]) (minus p z), untr h (minus p z))
    ⟨⟨a, h, minus p z, row, mem_tr.mp hp, rfl⟩, newly, met⟩

theorem blocked (cov : CoversStep out t m) (len : x.length ≤ m)
    (sep : Sep x w) (holds : Holds out x w) (hpw : p ∉ w)
    (ne : rs ≠ []) (bad : ∀ r ∈ rs, Bad t x w p r)
    (stuck : ∀ q, (∀ r ∈ rs, q ∈ r.2) → plus q p ∈ x) : False := by
  have act : tr (support rs) p ⊆ x := by
    intro b hb
    rcases (mem_support ne).mp (mem_tr.mp hb) with h | h
    · obtain ⟨r, hr, hq⟩ := mem_carrier.mp h
      exact (bad r hr).2.1 (mem_tr.mpr hq)
    · simpa using stuck (minus b p) h
  have bound := (sortPts_nodup _).length_le_of_subset (back_sub act)
  simp only [untr, List.length_map] at bound
  have witness := cov.2 rs ne (fun r hr => (bad r hr).1) (Nat.le_trans bound len)
  obtain ⟨b, hb, bw⟩ := hits_of_cover sep holds witness act
  rcases List.mem_cons.mp (mem_tr.mp hb) with h | h
  · have eq : b = p := by simpa [h] using (show plus (minus b p) p = b from by simp).symm
    exact hpw (eq ▸ bw)
  · obtain ⟨r, hr, hq⟩ := mem_whites.mp (mem_diff.mp h).1
    exact (bad r hr).2.2 ⟨b, mem_tr.mpr hq, bw⟩

end Back
open Back

/-- 通用倒推引理。若空白应不能满足全部子行，就找一个共同的空点。 -/
theorem lb_step {t out : ReqTable} {m : Nat} {x w : PS} {p : Pt}
    (good : Good t (m+1)) (cov : CoversStep out t m)
    (len : x.length ≤ m) (sep : Sep x w) (holds : Holds out x w) (hpw : p ∉ w) :
    ∃ y, Reply (p :: x) w y ∧ Holds t (p :: x) (y ++ w) := by
  classical
  have old := inherit good cov len sep holds
  let rs := (allRoots t).filter fun r => decide (Bad t x w p r)
  have mem (r) : r ∈ rs ↔ Bad t x w p r := by
    simp only [rs, List.mem_filter, decide_eq_true_eq, mem_allRoots]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  by_cases ne : rs = []
  · exact ⟨[], Or.inl rfl, answer old fun r h => False.elim (List.ne_nil_of_mem ((mem r).mpr h) ne)⟩
  have bad := fun r hr => (mem r).mp hr
  have feasible : ∃ q, (∀ r ∈ rs, q ∈ r.2) ∧ plus q p ∉ x := by
    apply Classical.byContradiction
    intro hn
    apply blocked cov len sep holds hpw ne bad
    intro q hq
    apply Classical.byContradiction
    intro h
    exact hn ⟨q, hq, h⟩
  obtain ⟨q, hq, freeX⟩ := feasible
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs ne
  have q0 : q ≠ O := fun eq => root_excludes good (bad r hr).1 (eq ▸ hq r hr)
  have neq : plus q p ≠ p := fun eq => q0 (by simpa using congrArg (minus · p) eq)
  have atRow (s) (hs : s ∈ rs) : plus q p ∈ tr s.2 p := by simpa using hq s hs
  have freeW : plus q p ∉ w := fun hw => (bad r hr).2.2 ⟨_, atRow r hr, hw⟩
  refine ⟨[plus q p], Or.inr ⟨_, ?_, freeW, rfl⟩, answer old ?_⟩
  · simp [neq, freeX]
  · intro s hs
    exact ⟨_, atRow s ((mem s).mpr hs), by simp⟩

end LB
