import LowerCore.EvalProofRows

/-! 论文 §6.3 的求值一致性。凡弃权不能通过的局面，一个合法解必落在
每个失败测试的依赖域内。检查器在交集中试点后仍要对全部活跃测试核实。 -/
namespace LB.EV

variable {d : Nat} {ix : Index} {c : Goal} {x w : PS} {es : Links}
  {g : Meanings} {rs : Records}

private theorem scan_solution {m : Nat}
    (hm : ∀ e ∈ es, MonOn (domain e) (Passed c e))
    (scan : Scan (fun e => Passed c e w) (code (scopeOf x (es.map domain))) es
      none (some m)) :
    (∃ y, Reply x w y ∧ AllOK c es (y ++ w)) ↔
      ∃ p ∈ scopeOf x (es.map domain), WhiteCandidate c es (scopeOf x (es.map domain)) m w p := by
  constructor
  · rintro ⟨y, hy, hs⟩
    obtain ⟨e, he, bad⟩ := scan.missed (by simp)
    rcases hy with rfl | ⟨p, hx, hw, rfl⟩
    · exact False.elim (bad (hs e he))
    have needed : ∀ f ∈ es, ¬Passed c f w → p ∈ domain f := by
      intro f hf hn
      apply Classical.byContradiction
      intro outside
      apply hn
      refine hm f hf (p :: w) w ?_ (hs f hf)
      intro q hq hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact False.elim (outside hq)
      · exact hmem
    have hp : p ∈ scopeOf x (es.map domain) :=
      mem_scopeOf.mpr ⟨⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, needed e he bad⟩, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have bit : m.testBit i = true := by
      refine (available_some _ _).mp ((scan.atBit i).mpr ⟨available_none _, ?_⟩)
      exact fun f hf hn => (bit_mask _ _ _).mpr ⟨p, needed f hf hn, hi⟩
    refine ⟨p, hp, (nonzero_bit _).mpr ⟨i, ?_⟩, hw, hs⟩
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨bit, (bit_at _ _ _).mpr hi⟩
  · rintro ⟨p, hp, _, hw, hs⟩
    exact ⟨[p], Or.inr ⟨p, (mem_scopeOf.mp hp).2, hw, rfl⟩, hs⟩

private theorem rows_of_children {run : Runner} (hr : Runs g ix c run)
    (nodes : ∀ n ∈ rs, makeNode ix n.black = n) :
    RowsOK g (Can ix c) run x (active (linkTable rs) shiftLink x) :=
  fun _ hw _ he _ hc => fails_correct hr nodes hw he hc

private theorem inner_runs (env : Coherent g d ix c)
    (nodes : ∀ n ∈ rs, makeNode ix n.black = n) (hr : Runs g ix c (eval d)) :
    Runs g (parentIndex rs) (Can ix c) (eval (d+1)) := by
  intro x w hw cache hc
  let es := active (linkTable rs) shiftLink x
  let ps := scopeOf x (es.map domain)
  let run := memo d (eval d)
  have ok : RowsOK g (Can ix c) run x es := rows_of_children (memo_runs env hr) nodes
  have hm : ∀ e ∈ es, MonOn (domain e) (Passed (Can ix c) e) := by
    intro e he
    have h := env.model.can_mon e.child.black
    rw [nodes _ (active_child he)] at h
    exact passed_mon h
  have eq : Can (parentIndex rs) (Can ix c) x w ↔
      ∃ y, Reply x w y ∧ AllOK (Can ix c) es (y ++ w) := by
    unfold Can
    rw [sep_diff hw]
    rfl
  rw [eq]
  change Answer _ _ _
    (let (s, k) := common run w (encoded ps es) none cache
     match s with
     | none => (false, k)
     | some 0 => (true, k)
     | some m => unresolved run (encoded ps es) (bits ps) m w ps k)
  have summary := common_correct ps ok hw none cache hc
  generalize heq : common run w (encoded ps es) none cache = r at summary ⊢
  obtain ⟨s, k⟩ := r
  obtain ⟨scan, hk⟩ := summary
  change Scan (fun e => Passed (Can ix c) e w) (code ps) es none s at scan
  change Reliable g k at hk
  cases s with
  | none =>
    exact ⟨⟨fun _ => ⟨[], Or.inl rfl, (scan.empty.mp rfl).2⟩, fun _ => rfl⟩, hk⟩
  | some m =>
    rw [scan_solution hm scan]
    cases m with
    | zero =>
      refine ⟨?_, hk⟩
      change true = false ↔ _
      simp [WhiteCandidate]
    | succ m =>
      exact unresolved_correct ps (m+1) ok hw ps (fun _ hp => (mem_scopeOf.mp hp).2) k hk

theorem eval_runs (env : Coherent g d ix c) : Runs g ix c (eval d) := by
  induction env with
  | top t _ =>
    intro x w hw cache hc
    exact ⟨eval_leaf t hw cache, hc⟩
  | next _ prev nodes _ ih => exact inner_runs prev nodes ih

theorem eval_correct (model : Model d ix c) (x w : PS) (hw : Sep x w)
    (cache : Cache) (hc : CacheOK model cache) :
    ((eval d (makeNode ix x) w cache).1 = false ↔ Can ix c x w) ∧
    CacheOK model (eval d (makeNode ix x) w cache).2 := by
  obtain ⟨g, env, hcache⟩ := hc
  have ans := eval_runs env x w hw cache hcache
  exact ⟨ans.1, g, env, ans.2⟩

theorem allPass_correct (model : Model d ix c) (x w : PS) (hw : Sep x w) :
    (allPass d (makeNode ix x) w default).1 = true ↔ Post ix c x w := by
  cases model with
  | top t => exact passed_leaf t hw _
  | next rs prev nodes =>
    obtain ⟨g, env⟩ := exists_coherent prev
    let es := active (linkTable rs) shiftLink x
    let ps := scopeOf x (es.map domain)
    have ok := rows_of_children (x := x) (memo_runs env (eval_runs env)) nodes
    exact (passed_correct ps ok hw default (reliable_default g)).1

end LB.EV
