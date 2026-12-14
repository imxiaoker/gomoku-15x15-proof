import Gomoku.Threats

namespace Gomoku
open Color

-- 按证书格点编号依次排列，供计数和遍历使用。
def cells : List Cell :=
  (List.finRange 15).flatMap fun r => (List.finRange 15).map (fun c => (r, c))

theorem mem_cells (p : Cell) : p ∈ cells := by
  rcases p with ⟨r,c⟩
  simp [cells]

theorem cells_nodup : cells.Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro r _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange 15).imp fun {_ _} h e => h (congrArg Prod.snd e)
  · apply (List.nodup_finRange 15).imp
    intro r s h x hx y hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
    exact fun e => h (congrArg Prod.fst e)

def stones (X : Board) (c : Color) := (cells.map X).count (some c)

-- 按格式 §2 的编号排列。用左右镜像与转置生成全部变换。
inductive Sym where
  | id | cw | half | ccw | lr | ud | diag | anti
  deriving Repr, DecidableEq

namespace Sym
def inv : Sym → Sym
  | .cw => .ccw
  | .ccw => .cw
  | s => s

private def flipN {n : Nat} (x : Fin (n+1)) : Fin (n+1) := ⟨n - x.val, by omega⟩
private theorem twice {n : Nat} (x : Fin (n+1)) : flipN (flipN x) = x := by
  simp [flipN, Fin.ext_iff]; omega

private def mirror (p : Cell) : Cell := (p.1, flipN p.2)
private def swap (p : Cell) : Cell := (p.2, p.1)

def cell : Sym → Cell → Cell
  | .id => fun p => p
  | .cw => mirror ∘ swap
  | .half => mirror ∘ swap ∘ mirror ∘ swap
  | .ccw => swap ∘ mirror
  | .lr => mirror
  | .ud => swap ∘ mirror ∘ swap
  | .diag => swap
  | .anti => mirror ∘ swap ∘ mirror

@[simp] theorem inv_inv (s : Sym) : s.inv.inv = s := by cases s <;> rfl
@[simp] theorem cancel (s : Sym) (p : Cell) : s.inv.cell (s.cell p) = p := by
  cases s <;> simp [inv, cell, mirror, swap, Function.comp_def, twice]

@[simp] theorem cancel' (s : Sym) (p : Cell) : s.cell (s.inv.cell p) = p := by
  simpa using cancel s.inv p

theorem inj (s : Sym) {p q : Cell} (h : s.cell p = s.cell q) : p = q := by
  simpa using congrArg s.inv.cell h

theorem onto (s : Sym) (q : Cell) : ∃ p, s.cell p = q := ⟨_, s.cancel' q⟩

def act (s : Sym) (X : Board) : Board := fun p => X (s.inv.cell p)

@[simp] theorem at_cell (s : Sym) (X : Board) (p : Cell) : s.act X (s.cell p) = X p := by
  simp [act]

@[simp] theorem undo (s : Sym) (X : Board) : s.inv.act (s.act X) = X := by
  funext p; simp [act]

@[simp] theorem redo (s : Sym) (X : Board) : s.act (s.inv.act X) = X := by
  simpa using undo s.inv X

theorem on_put (s : Sym) (X : Board) (c : Color) (p : Cell) :
    put (s.act X) c (s.cell p) = s.act (put X c p) := by
  funext q
  obtain ⟨v, rfl⟩ := s.onto q
  have e : s.cell v = s.cell p ↔ v = p := ⟨s.inj, congrArg s.cell⟩
  rw [at_cell]
  simp only [put, e, at_cell]

theorem preserves_count (s : Sym) (X : Board) (c : Color) :
    stones (s.act X) c = stones X c := by
  have nd : (cells.map s.inv.cell).Nodup :=
    List.pairwise_map.mpr (cells_nodup.imp fun {_ _} h e => h (s.inv.inj e))
  have perm : (cells.map s.inv.cell).Perm cells := by
    apply (List.perm_ext_iff_of_nodup nd cells_nodup).mpr
    intro p
    refine ⟨fun _ => mem_cells p, fun _ => ?_⟩
    exact List.mem_map.mpr ⟨_, mem_cells _, s.cancel p⟩
  unfold stones
  have h := (perm.map X).count_eq (some c)
  rw [List.map_map] at h
  exact h

-- 用五个下标的满射记录窗口的重新定向，允许反转方向。
def MapsWindows (f : Cell → Cell) : Prop :=
  ∀ w : Window, ∃ v : Window, ∃ u : Fin 5 → Fin 5,
    (∀ i, ∃ j, u j = i) ∧ (∀ j, v.cell j = f (w.cell (u j)))

theorem MapsWindows.comp {f g : Cell → Cell} (a : MapsWindows f) (b : MapsWindows g) :
    MapsWindows (f ∘ g) := by
  intro w
  obtain ⟨v, u, ontoU, hu⟩ := b w
  obtain ⟨z, t, ontoT, ht⟩ := a v
  refine ⟨z, u ∘ t, ?_, fun i => ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ := ontoU i
    obtain ⟨k, rfl⟩ := ontoT j
    exact ⟨k, rfl⟩
  · rw [ht, hu]; rfl

private theorem flip_onto (i : Fin 5) : ∃ j, flipN j = i := ⟨_, twice i⟩
private theorem id_onto (i : Fin 5) : ∃ j, (fun t => t) j = i := ⟨i, rfl⟩

private theorem mirror_windows : MapsWindows mirror := by
  intro w
  cases w
  case' row r c => refine ⟨.row r (flipN c), flipN, flip_onto, ?_⟩
  case' col r c => refine ⟨.col r (flipN c), _, id_onto, ?_⟩
  case' downRight r c => refine ⟨.downLeft r (flipN c), _, id_onto, ?_⟩
  case' downLeft r c => refine ⟨.downRight r (flipN c), _, id_onto, ?_⟩
  all_goals intro i; simp [Window.cell, mirror, flipN, Fin.ext_iff] <;> omega

private theorem swap_windows : MapsWindows swap := by
  intro w
  cases w with
  | row r c => exact ⟨.col c r, _, id_onto, fun _ => rfl⟩
  | col r c => exact ⟨.row c r, _, id_onto, fun _ => rfl⟩
  | downRight r c => exact ⟨.downRight c r, _, id_onto, fun _ => rfl⟩
  | downLeft r c =>
    refine ⟨.downLeft c r, flipN, flip_onto, fun i => ?_⟩
    simp [Window.cell, swap, flipN, Fin.ext_iff] <;> omega

theorem windows (s : Sym) : MapsWindows s.cell := by
  have h := mirror_windows
  have d := swap_windows
  cases s with
  | id => exact fun w => ⟨w, _, id_onto, fun _ => rfl⟩
  | cw => exact h.comp d
  | half => exact h.comp (d.comp (h.comp d))
  | ccw => exact d.comp h
  | lr => exact h
  | ud => exact d.comp (h.comp d)
  | diag => exact d
  | anti => exact h.comp (d.comp h)

variable {X : Board} {c : Color} {p : Cell}
theorem mapFive (s : Sym) (h : Five X c) : Five (s.act X) c := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨v, _, _, hv⟩ := s.windows w
  exact ⟨v, fun i => by rw [hv, at_cell, hw]⟩

@[simp] theorem five (s : Sym) : Five (s.act X) c ↔ Five X c :=
  ⟨fun h => by simpa only [undo] using s.inv.mapFive h, s.mapFive⟩

@[simp] theorem live (s : Sym) : Live (s.act X) ↔ Live X := by simp [Live]

theorem mapFP (s : Sym) (h : FP X c p) : FP (s.act X) c (s.cell p) := by
  obtain ⟨free, w, ⟨i, hi⟩, rest⟩ := h
  obtain ⟨v, u, surj, hv⟩ := s.windows w
  obtain ⟨j, hj⟩ := surj i
  refine ⟨by rwa [at_cell], v, ⟨j, by rw [hv, hj, hi]⟩, ?_⟩
  intro t ne
  rw [hv, at_cell]
  exact rest _ fun e => ne (by rw [hv, e])

@[simp] theorem fp (s : Sym) : FP (s.act X) c (s.cell p) ↔ FP X c p :=
  ⟨fun h => by simpa only [undo, cancel] using s.inv.mapFP h, s.mapFP⟩

theorem mapF4 (s : Sym) (h : F4 X c p) : F4 (s.act X) c (s.cell p) := by
  obtain ⟨a, q, b, ne, w, ⟨i, hi⟩, ⟨j, hj⟩, rest⟩ := h
  obtain ⟨v, u, surj, hv⟩ := s.windows w
  obtain ⟨k, hk⟩ := surj i
  obtain ⟨l, hl⟩ := surj j
  refine ⟨by rwa [at_cell], s.cell q, by rwa [at_cell], fun e => ne (s.inj e), v,
    ⟨k, by rw [hv, hk, hi]⟩, ⟨l, by rw [hv, hl, hj]⟩, ?_⟩
  intro t nq np
  rw [hv, at_cell]
  exact rest _ (fun e => nq (by rw [hv, e])) (fun e => np (by rw [hv, e]))

@[simp] theorem f4 (s : Sym) : F4 (s.act X) c (s.cell p) ↔ F4 X c p :=
  ⟨fun h => by simpa only [undo, cancel] using s.inv.mapF4 h, s.mapF4⟩

theorem mapBW (s : Sym) {t : Color} {d : Nat} (h : BW ⟨X, t⟩ d) :
    BW ⟨s.act X, t⟩ d := by
  induction d generalizing X t with
  | zero => rw [BW] at h; contradiction
  | succ d ih =>
    cases t <;> rw [BW] at h ⊢
    · obtain ⟨m, free, step⟩ := h
      refine ⟨s.cell m, by rwa [at_cell], ?_⟩
      rw [on_put, five]
      exact step.imp_right fun ⟨short, tail⟩ => ⟨short, ih tail⟩
    · obtain ⟨⟨p, free⟩, all⟩ := h
      refine ⟨⟨s.cell p, by rwa [at_cell]⟩, fun w hw => ?_⟩
      obtain ⟨v, rfl⟩ := s.onto w
      rw [at_cell] at hw
      rw [on_put, five]
      exact ⟨(all v hw).1, ih (all v hw).2⟩

theorem bw (s : Sym) {t : Color} {d : Nat} : BW ⟨s.act X, t⟩ d ↔ BW ⟨X, t⟩ d :=
  ⟨fun h => by simpa only [undo] using s.inv.mapBW h, s.mapBW⟩
end Sym
end Gomoku
