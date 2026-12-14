import Gomoku.Certificate

namespace Gomoku
open Color
variable {C : Certificate} {X : Board} {t : Color} {u : Node}
  {D Z : Registry} {rs : List Request} {r : Request}

-- 把根的两张不重复格点表与棋形计数对应起来。
theorem stones_list {l : List Cell} (nd : l.Nodup) (h : ∀ p, X p = some t ↔ p ∈ l) :
    stones X t = l.length := by
  unfold stones
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  apply List.Perm.length_eq
  apply (List.perm_ext_iff_of_nodup (List.Pairwise.filter _ cells_nodup) nd).mpr
  intro p
  simp [mem_cells, h]

theorem Certificate.RootOK.counts (ok : C.RootOK) : Counts C.board C.turn := by
  obtain ⟨ndb, ndw, disj, choices, _⟩ := ok
  have b : stones C.board black = C.blacks.length := by
    apply stones_list ndb
    intro p
    by_cases h : p ∈ C.blacks <;> by_cases g : p ∈ C.whites <;> simp [Certificate.board, h, g]
  have w : stones C.board white = C.whites.length := by
    apply stones_list ndw
    intro p
    by_cases h : p ∈ C.blacks
    · simp [Certificate.board, h, disj p h]
    · simp [Certificate.board, h]
  unfold Certificate.turn
  split <;> simp only [Counts, b, w] <;> omega

theorem stones_put {p : Cell} (free : X p = none) (a b : Color) :
    stones (put X a p) b = stones X b + if a = b then 1 else 0 := by
  have perm := List.perm_cons_erase (mem_cells p)
  have rest : (cells.erase p).map (put X a p) = (cells.erase p).map X := by
    apply List.map_congr_left
    intro z hz
    exact put_other (cells_nodup.mem_erase_iff.mp hz).1
  unfold stones
  rw [(perm.map (put X a p)).count_eq, (perm.map X).count_eq]
  simp [rest, free, List.count_cons]

theorem Counts.afterBlack {p : Cell} (h : Counts X black) (free : X p = none) :
    Counts (put X black p) white := by
  simp [Counts, stones_put free] at *
  omega

theorem Counts.afterWhite {p : Cell} (h : Counts X white) (free : X p = none) :
    Counts (put X white p) black := by
  simp [Counts, stones_put free] at *
  omega

theorem Counts.unique {a b : Color} (h : Counts X a) (g : Counts X b) : a = b := by
  cases a <;> cases b <;> simp [Counts] at * <;> omega

theorem Counts.symm (s : Sym) (h : Counts X t) : Counts (s.act X) t := by
  cases t <;> simp [Counts, Sym.preserves_count] at * <;> assumption

-- 前向方向。子请求的实际局面必须是轮黑、无五连。
theorem WhiteOK.child {cap : Nat} {W : WhitePart} {β : Int} (ok : WhiteOK cap X β W)
    (live : Live X) (side : Counts X white) (mem : r ∈ children X β W) :
    Live r.actual ∧ Counts r.actual black := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
  exact ⟨live.afterWhite ok.safe (ok.explicitFree e he), side.afterWhite (ok.explicitFree e he)⟩

theorem Checked.child {cap : Nat} (ok : Checked cap X u) (live : Live X)
    (mem : r ∈ jobs X u) : Live r.actual ∧ Counts r.actual black := by
  rcases u with ⟨b, body⟩
  cases body with
  | V => simp [jobs] at mem
  | W W =>
    simp only [Checked, Body.turn] at ok
    exact ok.2.child live ok.1 mem
  | M m W =>
    simp only [Checked, Body.turn] at ok
    obtain ⟨counts, free, ⟨_, empty⟩ | ⟨short, part⟩⟩ := ok
    · simp [jobs, children, empty.2.2] at mem
    · exact part.child (live.afterBlack free short) (counts.afterBlack free) mem

-- R1 已登记的棋形不可改写，R2 对所有输入引用均成立。
theorem Visit.stable (run : Visit C D rs Z) {i : Nat} (seen : D i = some X) : Z i = some X := by
  induction run with
  | done => exact seen
  | revisit _ _ _ _ ih => exact ih seen
  | @fresh D Z r rest u _ fresh _ _ _ ih =>
    have ne : i ≠ r.ref.id := by
      intro e
      rw [e, fresh] at seen; contradiction
    exact ih (by simp [register, ne, seen])

structure Linked (C : Certificate) (Z : Registry) (r : Request) : Prop where
  same : Z r.ref.id = some r.localBoard
  budget : ∃ u, C.nodes[r.ref.id]? = some u ∧ (u.bound : Int) ≤ r.budget

theorem Visit.links (run : Visit C D rs Z) (mem : r ∈ rs) : Linked C Z r := by
  induction run with
  | done => contradiction
  | revisit node same within next ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst r; exact ⟨next.stable same, _, node, within⟩
    exact ih tail
  | fresh node _ within _ next ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · subst r; exact ⟨next.stable (by simp [register]), _, node, within⟩
    exact ih (List.mem_append_right _ tail)

-- R3 完成时的局面和出边事实可以传递到终表，包括在子树中被重访的结点。
def Registered (C : Certificate) (Z D : Registry) : Prop :=
  ∀ (i : Nat) (X : Board) (u : Node), D i = some X → C.nodes[i]? = some u →
    Live X ∧ Checked C.cap X u ∧ ∀ r ∈ jobs X u, Linked C Z r

theorem Visit.registered (run : Visit C D rs Z)
    (prior : Registered C Z D) (valid : ∀ r ∈ rs, Live r.actual) :
    Registered C Z Z := by
  induction run with
  | done => exact prior
  | revisit _ _ _ _ ih =>
    exact ih prior fun req h => valid req (List.mem_cons_of_mem _ h)
  | @fresh D Z r rest u node _ _ checked next ih =>
    have live : Live r.localBoard := r.ref.sym.inv.live.mpr (valid r (by simp))
    apply ih
    · intro j Y v hy hn
      by_cases eq : j = r.ref.id
      · subst j
        simp [register] at hy
        rw [node] at hn
        cases hn
        subst Y
        exact ⟨live, checked, fun q h => next.links (List.mem_append_left _ h)⟩
      · exact prior j Y v (by simpa [register, eq] using hy) hn
    · intro q h
      rcases List.mem_append.mp h with m | m
      · exact (checked.child live m).1
      · exact valid q (List.mem_cons_of_mem _ m)

theorem Accepted.registered (h : Accepted C Z) : Registered C Z Z := by
  apply h.dfs.registered
  · intro i X u seen
    simp [blank] at seen
  · intro q m
    obtain rfl := List.mem_singleton.mp m
    exact h.rootOK.2.2.2.2

theorem Accepted.start (h : Accepted C Z) : Linked C Z C.start := h.dfs.links (by simp)

end Gomoku
