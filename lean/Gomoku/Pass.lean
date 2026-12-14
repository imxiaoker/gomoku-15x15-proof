import Gomoku.Threats

namespace Gomoku
open Color

-- §9。满盘无五仍为和棋。白弃权消耗一个半步并换边，黑不能弃权。
def PassBW : Position → Nat → Prop
  | _, 0 => False
  | ⟨X, black⟩, d+1 => ∃ m, X m = none ∧
      (Five (put X black m) black ∨
        (¬ Five (put X black m) black ∧ PassBW ⟨put X black m, white⟩ d))
  | ⟨X, white⟩, d+1 => (∃ w, X w = none) ∧ PassBW ⟨X, black⟩ d ∧
      ∀ w, X w = none → ¬ Five (put X white w) white ∧ PassBW ⟨put X white w, black⟩ d

-- X 为实盘，Y 为按原策略演进的想象棋盘。两盘的差异只允许是虚拟白子。
def Virtual (X Y : Board) : Prop :=
  ∀ p, X p = Y p ∨ (X p = none ∧ Y p = some white)

namespace Virtual
variable {X Y : Board} {p : Cell}

theorem free (h : Virtual X Y) (e : Y p = none) : X p = none := by
  rcases h p with eq | ⟨emp, _⟩
  · exact eq.trans e
  · exact emp

theorem blackFive (h : Virtual X Y) : Five X black ↔ Five Y black := by
  constructor <;> rintro ⟨w, same⟩ <;> refine ⟨w, fun i => ?_⟩
  · have b := same i
    rcases h (w.cell i) with eq | ⟨emp, _⟩
    · exact eq.symm.trans b
    · rw [emp] at b; contradiction
  · have b := same i
    rcases h (w.cell i) with eq | ⟨_, ghost⟩
    · exact eq.trans b
    · rw [ghost] at b; contradiction

theorem whiteFive (h : Virtual X Y) (win : Five X white) : Five Y white := by
  obtain ⟨w, same⟩ := win
  refine ⟨w, fun i => ?_⟩
  rcases h (w.cell i) with eq | ⟨_, ghost⟩
  · exact eq.symm.trans (same i)
  · exact ghost

theorem both (h : Virtual X Y) (t : Color) (q : Cell) :
    Virtual (put X t q) (put Y t q) := by
  intro z
  by_cases e : z = q
  · subst z; exact .inl (by simp)
  · rw [put_other e, put_other e]; exact h z

theorem skip (h : Virtual X Y) (e : Y p = none) : Virtual X (put Y white p) := by
  intro z
  by_cases eq : z = p
  · subst z; exact .inr ⟨h.free e, put_same⟩
  · rw [put_other eq]; exact h z

theorem respond (h : Virtual X Y) (avail : ∃ p, Y p = none) (hw : X p = none) :
    ∃ z, Y z = none ∧ Virtual (put X white p) (put Y white z) := by
  rcases h p with eq | ⟨_, ghost⟩
  · exact ⟨p, eq.symm.trans hw, h.both white p⟩
  obtain ⟨v, hv⟩ := avail
  have placed : Virtual (put X white p) Y := by
    intro z
    by_cases e : z = p
    · subst z; exact .inl (put_same.trans ghost.symm)
    · rw [put_other e]; exact h z
  exact ⟨v, hv, placed.skip hv⟩

theorem simulate (h : Virtual X Y) {s : Color} {d : Nat} (win : BW ⟨Y, s⟩ d) :
    PassBW ⟨X, s⟩ d := by
  induction d generalizing X Y s with
  | zero => rw [BW] at win; contradiction
  | succ d ih =>
    cases s <;> rw [BW] at win <;> rw [PassBW]
    · obtain ⟨m, emp, step⟩ := win
      have next := h.both black m
      refine ⟨m, h.free emp, ?_⟩
      rw [next.blackFive]
      exact step.imp_right fun ⟨short, tail⟩ => ⟨short, ih next tail⟩
    · obtain ⟨p, hp⟩ := win.1
      refine ⟨⟨p, h.free hp⟩, ih (h.skip hp) (win.2 p hp).2, fun w hw => ?_⟩
      obtain ⟨z, hz, next⟩ := h.respond win.1 hw
      exact ⟨fun five => (win.2 z hz).1 (next.whiteFive five), ih next (win.2 z hz).2⟩
end Virtual

-- 引理 14。适用于两个轮走方，反过来只要不取弃权分支。
theorem pass_iff {P : Position} {d : Nat} : PassBW P d ↔ BW P d := by
  rcases P with ⟨X, t⟩
  refine ⟨fun win => ?_, fun h => Virtual.simulate (fun _ => .inl rfl) h⟩
  induction d generalizing X t with
  | zero => rw [PassBW] at win; contradiction
  | succ d ih =>
    cases t <;> rw [PassBW] at win <;> rw [BW]
    · obtain ⟨m, free, step⟩ := win
      exact ⟨m, free, step.imp_right fun ⟨short, tail⟩ => ⟨short, ih _ _ tail⟩⟩
    · exact ⟨win.1, fun w hw => ⟨(win.2.2 w hw).1, ih _ _ (win.2.2 w hw).2⟩⟩

end Gomoku
