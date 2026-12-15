import LowerCore.EvalProofBits

/-! 一次计算的子表环境。深度决定对应的测试族，每个缓存键还保存完整黑集
和被投影的白集。命中必须返回该族的语义值，未命中时先完成子计算再写入。 -/
namespace LB.EV

abbrev Meanings := Nat → Goal

inductive Coherent (g : Meanings) : Nat → Index → Goal → Prop
  | top (t : ReqTable) (atTop : g 0 = Can (leafIndex t) emptyGoal) :
      Coherent g 0 (leafIndex t) emptyGoal
  | next {d : Nat} {ix : Index} {c : Goal} (rs : Records)
      (prev : Coherent g d ix c) (nodes : ∀ n ∈ rs, makeNode ix n.black = n)
      (atNext : g (d+1) = Can (parentIndex rs) (Can ix c)) :
      Coherent g (d+1) (parentIndex rs) (Can ix c)

variable {d : Nat} {ix : Index} {c : Goal} {g : Meanings}

theorem Coherent.model (env : Coherent g d ix c) : Model d ix c := by
  induction env with
  | top t _ => exact .top t
  | next rs _ nodes _ ih => exact .next rs ih nodes

theorem Coherent.current (env : Coherent g d ix c) : g d = Can ix c := by
  cases env <;> assumption

private theorem Coherent.agree (env : Coherent g d ix c) (g' : Meanings)
    (eq : ∀ i ≤ d, g' i = g i) : Coherent g' d ix c := by
  induction env with
  | top t ht => exact .top t ((eq 0 (by omega)).trans ht)
  | next rs _ nodes h ih =>
    exact .next rs (ih fun i hi => eq i (by omega)) nodes ((eq _ (by omega)).trans h)

theorem exists_coherent (model : Model d ix c) : ∃ g, Coherent g d ix c := by
  induction model with
  | top t => exact ⟨fun _ => Can (leafIndex t) emptyGoal, .top t rfl⟩
  | @next d ix c rs _ nodes ih =>
    obtain ⟨g, hg⟩ := ih
    let g' : Meanings := fun i => if i ≤ d then g i else Can (parentIndex rs) (Can ix c)
    exact ⟨g', .next rs (hg.agree g' (fun i hi => ite_eq_left hi)) nodes
      (ite_eq_right (by omega))⟩

def Reliable (g : Meanings) (cache : Cache) : Prop :=
  ∀ (k : Nat × PS × PS) b, cache.entries[k]? = some b → (b = false ↔ g k.1 k.2.1 k.2.2)

def CacheOK (_ : Model d ix c) (cache : Cache) : Prop :=
  ∃ g, Coherent g d ix c ∧ Reliable g cache

theorem reliable_default (g : Meanings) : Reliable g default := by
  intro k b hb
  change (∅ : Std.HashMap (Nat × PS × PS) Bool)[k]? = some b at hb
  simp at hb

theorem cache_default (model : Model d ix c) : CacheOK model default := by
  obtain ⟨g, hg⟩ := exists_coherent model
  exact ⟨g, hg, reliable_default g⟩

private theorem Reliable.store {cache : Cache} (hc : Reliable g cache)
    (k : Nat × PS × PS) (b : Bool) (hb : b = false ↔ g k.1 k.2.1 k.2.2) :
    Reliable g {cache with entries := cache.entries.insert k b} := by
  intro k' b' he
  simp only [Std.HashMap.getElem?_insert, beq_iff_eq] at he
  split at he
  · rename_i eq
    subst k'
    exact Option.some.inj he ▸ hb
  · exact hc _ _ he

def Answer (g : Meanings) (polarity : Bool) (p : Prop) (result : Bool × Cache) : Prop :=
  (result.1 = polarity ↔ p) ∧ Reliable g result.2

def Runs (g : Meanings) (ix : Index) (c : Goal) (run : Runner) : Prop :=
  ∀ x w, Sep x w → ∀ cache, Reliable g cache →
    Answer g false (Can ix c x w) (run (makeNode ix x) w cache)

theorem can_project (model : Model d ix c) (x w : PS) :
    Can ix c x (project (makeNode ix x) w) ↔ Can ix c x w := by
  have hm := model.can_mon x
  exact ⟨hm _ _ (fun _ _ hp => (mem_project.mp hp).1),
    hm _ _ (fun _ hd hp => mem_project.mpr ⟨hp, hd⟩)⟩

theorem memo_runs {run : Runner} (env : Coherent g d ix c) (hr : Runs g ix c run) :
    Runs g ix c (memo d run) := by
  intro x w hw cache hc
  have equiv := can_project env.model x w
  let u := project (makeNode ix x) w
  have hu : Sep x u := fun _ hx hp => hw hx (mem_project.mp hp).1
  unfold memo
  split
  · exact hr x w hw cache hc
  simp only [makeNode_black]
  split
  · rename_i b he
    have hb : b = false ↔ g d x u := hc _ _ he
    rw [env.current] at hb
    exact ⟨hb.trans equiv, hc⟩
  · have ha := hr x u hu {cache with misses := cache.misses + 1} hc
    generalize hk : run (makeNode ix x) u {cache with misses := cache.misses + 1} = r at *
    obtain ⟨b, c'⟩ := r
    obtain ⟨hb, hc'⟩ := ha
    change b = false ↔ Can ix c x u at hb
    change Reliable g c' at hc'
    split
    · refine ⟨hb.trans equiv, hc'.store (d, x, u) b ?_⟩
      change b = false ↔ g d x u
      rwa [env.current]
    · exact ⟨hb.trans equiv, hc'⟩

-- 恢复父支撑所在坐标后，子黑集只多出被删点。即使该点已黑，也保留此行。
theorem child_black {rs : Records} {x : PS} {e : Link Node}
    (he : e ∈ active (linkTable rs) shiftLink x) {q : Pt} (hq : q ∈ e.child.black) :
    plus q e.offset ∈ x ∨ plus q e.offset = e.gap := by
  obtain ⟨n, _, p, _, b, hb, hk, rfl⟩ := link_origin he
  let a := anchor (n.black.erase p)
  change q ∈ n.black at hq
  change plus q (plus (minus O a) (anchor b)) ∈ x ∨
    plus q (plus (minus O a) (anchor b)) = plus (minus p a) (anchor b)
  have eq : plus q (plus (minus O a) (anchor b)) = plus (minus q a) (anchor b) := by
    simp [plus, minus, O]
    omega
  rw [eq]
  by_cases h : q = p
  · exact Or.inr (by rw [h])
  have hm : minus q a ∈ norm (n.black.erase p) :=
    List.mem_map.mpr ⟨q, (List.mem_erase_of_ne h).mpr hq, rfl⟩
  rw [hk] at hm
  exact Or.inl ((mem_parts.mp hb).subset (mem_untr.mp hm))

theorem fails_correct {run : Runner} (hr : Runs g ix c run) {rs : Records}
    (nodes : ∀ n ∈ rs, makeNode ix n.black = n) {x w : PS} (hw : Sep x w)
    {e : Link Node} (he : e ∈ active (linkTable rs) shiftLink x)
    {cache : Cache} (hc : Reliable g cache) :
    Answer g false (Passed (Can ix c) e w) (fails run e w cache) := by
  unfold fails
  split
  · rename_i h
    exact ⟨⟨fun _ => Or.inl (List.contains_iff_mem.mp h), fun _ => rfl⟩, hc⟩
  · rename_i h
    have hg : e.gap ∉ w := fun hp => h (List.contains_iff_mem.mpr hp)
    have sep : Sep e.child.black (untr w e.offset) := by
      intro q hq hwhite
      rw [mem_untr] at hwhite
      rcases child_black he hq with hx | eq
      · exact hw hx hwhite
      · exact hg (eq ▸ hwhite)
    have ha := hr _ _ sep cache hc
    rw [nodes _ (active_child he)] at ha
    simpa only [Passed, hg, false_or] using ha

end LB.EV
