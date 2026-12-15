import LowerCore.LocalStep
import LowerCore.EvalProof
import LowerCore.RecordExec
import LowerCore.Backward

/-! 空白查询筛选。逐项维持缓存不变量，并证明留下的行恰好对应不能同时答复的候选。 -/
namespace LB
open EV

variable {ix : Index} {d j : Nat} {c : Goal} {ks : Keys}

private theorem screen_spec (model : Model d ix c) (s : Layer) (hc : CacheOK model s.cache)
    (x : PS) :
    CacheOK model (screen ix d s x).cache ∧
    ∀ n, n ∈ (screen ix d s x).records ↔
      n ∈ s.records ∨ n = makeNode ix x ∧ ¬ Can ix c x [] := by
  have h := eval_correct model x [] (by simp [Sep]) s.cache hc
  dsimp only [screen]
  generalize he : eval d (makeNode ix x) [] s.cache = r at h ⊢
  obtain ⟨b, cache⟩ := r
  obtain ⟨hb, hk⟩ := h
  change b = false ↔ Can ix c x [] at hb
  refine ⟨hk, fun n => ?_⟩
  cases b <;> simp [← hb, or_comm]

private theorem fold_spec (model : Model d ix c) (xs : List PS) (s : Layer)
    (hc : CacheOK model s.cache) (n : Node) :
    n ∈ (xs.foldl (screen ix d) s).records ↔ n ∈ s.records ∨
      ∃ x ∈ xs, n = makeNode ix x ∧ ¬ Can ix c x [] := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    have h := screen_spec model s hc x
    rw [List.foldl_cons, ih _ h.1, h.2]
    simp [or_assoc]

theorem classify_iff (model : Model d ix c) (n : Node) :
    n ∈ (classify ix d ks).records ↔
      ∃ x ∈ ks, n = makeNode ix x ∧ ¬ Can ix c x [] := by
  unfold classify
  rw [fold_spec model _ _ (cache_default model)]
  simp

theorem classify_exact (model : Model d ix c) :
    ∀ n ∈ (classify ix d ks).records, makeNode ix n.black = n := by
  intro n hn
  obtain ⟨x, _, rfl, _⟩ := (classify_iff model n).mp hn
  rw [makeNode_black]

theorem classify_complete (model : Model d ix c)
    (tested : ∀ t, Candidate ix j t → norm t ∈ ks) :
    Complete j ix c (classify ix d ks).records := by
  intro x w hx len sep bad
  obtain ⟨t, ht, sub, fails, fails0⟩ := localization model hx len sep bad
  refine ⟨makeNode ix (norm t), (classify_iff model _).mpr
    ⟨_, tested t ht, rfl, fails0⟩, anchor t, ?_⟩
  rw [makeNode_black, tr_norm]
  exact ⟨sub, fails⟩

theorem validFamily_sound {t : ReqTable} {m : Nat} (h : validFamily t m = true) :
    Good t m := by
  intro a b row
  obtain ⟨hs, key, mem⟩ := Back.row_iff.mp row
  have checked := List.all_eq_true.mp h (a, hs) key
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.isEmpty_iff] at checked
  obtain ⟨⟨⟨⟨lo, hi⟩, sorted⟩, zero⟩, guards⟩ := checked
  obtain ⟨disjoint, unique⟩ := guards b mem
  refine ⟨lo, hi, sorted, zero, ?_, unique ▸ eraseDups_nodup b⟩
  intro p hp hb
  have hmem := mem_inter.mpr ⟨hp, hb⟩
  rw [disjoint] at hmem
  contradiction

theorem shaped_of_ok {rs : Records} (h : rs.all (recOK j) = true) : Shaped rs := by
  intro n hn
  have checked := List.all_eq_true.mp h n hn
  simp only [recOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
  exact ⟨checked.1.1.1, checked.1.2⟩

end LB
