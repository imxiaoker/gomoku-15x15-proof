import Gomoku.Reach

namespace Gomoku
open Color
variable {C : Certificate} {X : Board} {Z : Registry} {r : Request} {i : Nat} {u : Node}

theorem WhiteOK.sound {β : Int} {cap : Nat} {W : WhitePart} (ok : WhiteOK cap X β W)
    (live : Live X)
    (sub : ∀ r ∈ children X β W, BWz ⟨r.actual, black⟩ r.budget) :
    BWz ⟨X, white⟩ β := by
  refine BWz.whiteTurn ok.available fun w hw => ⟨white_safe live ok.safe hw, ?_⟩
  by_cases ex : ∃ a, (w, a) ∈ W.replies
  · obtain ⟨a, ha⟩ := ex
    exact sub ⟨a, put X white w, β-1⟩ (List.mem_map.mpr ⟨(w,a), ha, rfl⟩)
  obtain ⟨R, line, all⟩ := ok.lineAndCover
  rcases all w hw (fun a m => ex ⟨a, m⟩) with basic | ⟨_, _, valid⟩
  · exact Basic.sound live ok.safe hw line basic
  exact (DEF live ok.safe hw valid).2

theorem Checked.sound {cap : Nat} (ok : Checked cap X u) (live : Live X)
    (pos : 1 ≤ u.bound)
    (sub : ∀ r ∈ jobs X u, BWz ⟨r.actual, black⟩ r.budget) :
    BWz ⟨X, u.body.turn⟩ u.bound := by
  rcases u with ⟨b, body⟩
  change 1 ≤ b at pos
  cases body with
  | M m W =>
    simp only [Checked] at ok
    obtain ⟨_, free, ⟨fp, _⟩ | ⟨short, valid⟩⟩ := ok
    · exact BWz.blackTurn free (by change (1 : Int) ≤ b; omega) (.inl fp.finish)
    · have ly := live.afterBlack free short
      exact BWz.blackTurn free (by change (1 : Int) ≤ b; omega)
        (.inr ⟨ly.1, valid.sound ly sub⟩)
  | W W =>
    simp only [Checked] at ok
    exact ok.2.sound live sub
  | V =>
    simp only [Checked] at ok
    have win := VCF_sound live ok.2
    have small : 2 * vcfDepth ((b : Int)+1) cap - 1 ≤ b := by
      unfold vcfDepth; omega
    simpa only [BWz, Int.toNat_natCast, Body.turn] using win.mono small

-- 每一条显式边的预算都严格下降，不依赖首次到达方向或结点的存储编号。
theorem jobs_decrease (m : r ∈ jobs X u) : r.budget < (u.bound : Int) := by
  rcases u with ⟨b, body⟩
  cases body <;> simp only [jobs, children, List.mem_map, List.not_mem_nil] at m
  all_goals
    obtain ⟨_, _, rfl⟩ := m
    simp only; omega

theorem Accepted.turnAt (h : Accepted C Z) (link : Linked C Z r)
    (node : C.nodes[r.ref.id]? = some u) {t : Color} (count : Counts r.actual t) :
    u.body.turn = t :=
  (h.registered _ _ _ link.same node).2.1.1.unique (count.symm r.ref.sym.inv)

-- 以严格上界 k 作归纳，一次性处理已在终表中登记的所有结点。
private theorem Accepted.below (h : Accepted C Z) (k : Nat) :
    ∀ i u X, C.nodes[i]? = some u → Z i = some X → u.bound < k →
      BW ⟨X, u.body.turn⟩ u.bound := by
  induction k with
  | zero => intro i u X _ _ k0; omega
  | succ k ih =>
    intro i u X node reg small
    obtain ⟨live, checked, links⟩ := h.registered i X u reg node
    have pos := (h.syntaxOK.2.2.2.2.2 u (Array.mem_of_getElem? node)).1
    have win : BWz ⟨X, u.body.turn⟩ u.bound := by
      refine checked.sound live pos ?_
      intro r edge
      have link := links r edge
      obtain ⟨v, get, le⟩ := link.budget
      have decrease := jobs_decrease edge
      have blackChild := h.turnAt link get (checked.child live edge).2
      have localWin := ih _ _ _ get link.same (by omega)
      rw [blackChild] at localWin
      have realWin := (r.ref.sym.inv.bw).mp localWin
      exact realWin.mono (by omega)
    simpa only [BWz, Int.toNat_natCast] using win

-- 规则文档定理 13，论文定理 6。覆盖每个编号，不能略过无登记结点。
theorem Accepted.each (h : Accepted C Z) (node : C.nodes[i]? = some u) :
    ∃ X, Z i = some X ∧ Live X ∧ BW ⟨X, u.body.turn⟩ u.bound := by
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp node
  obtain ⟨Y, reg⟩ := h.reached i lt
  exact ⟨Y, reg, (h.registered i Y u reg node).1,
    h.below (u.bound+1) i u Y node reg (by omega)⟩

theorem Accepted.root (h : Accepted C Z) (node : C.nodes[C.root.id]? = some u) :
    BW ⟨C.board, C.turn⟩ u.bound := by
  have turn := h.turnAt h.start node h.rootOK.counts
  have win := h.below (u.bound+1) _ _ _ node h.start.same (by omega)
  rw [turn] at win
  exact C.root.sym.inv.bw.mp win

theorem certificate_sound (h : Accepted C Z) :
    (∀ i u, C.nodes[i]? = some u → ∃ X, Z i = some X ∧ Live X ∧ BW ⟨X, u.body.turn⟩ u.bound) ∧
    (∃ u, C.nodes[C.root.id]? = some u ∧ BW ⟨C.board, C.turn⟩ u.bound) := by
  obtain ⟨n, hn, _⟩ := h.start.budget
  exact ⟨fun _ _ get => h.each get, n, hn, h.root hn⟩

end Gomoku
