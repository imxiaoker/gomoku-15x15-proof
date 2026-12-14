import Gomoku.Threats

namespace Gomoku
open Color

-- 引理 0。独立地用起点与四个单位方向定义任意长度的连线。
inductive Direction where
  | right | down | se | sw

def OnRay (d : Direction) (r c i : Nat) (p : Cell) : Prop :=
  match d with
  | .right => p.1.val = r ∧ p.2.val = c + i
  | .down => p.1.val = r + i ∧ p.2.val = c
  | .se => p.1.val = r + i ∧ p.2.val = c + i
  | .sw => p.1.val = r + i ∧ p.2.val + i = c

def Run (X : Board) (t : Color) : Prop :=
  ∃ d r c n, 5 ≤ n ∧ ∀ i, i < n → ∃ p, OnRay d r c i p ∧ X p = some t

theorem five_iff_run {X : Board} {t : Color} : Five X t ↔ Run X t := by
  constructor
  · rintro ⟨w, hw⟩
    cases w with
    | row r c => exact ⟨.right, r.val, c.val, 5, .refl, fun i hi => ⟨_, ⟨rfl, rfl⟩, hw ⟨i, hi⟩⟩⟩
    | col r c => exact ⟨.down, r.val, c.val, 5, .refl, fun i hi => ⟨_, ⟨rfl, rfl⟩, hw ⟨i, hi⟩⟩⟩
    | downRight r c => exact ⟨.se, r.val, c.val, 5, .refl, fun i hi => ⟨_, ⟨rfl, rfl⟩, hw ⟨i, hi⟩⟩⟩
    | downLeft r c =>
      refine ⟨.sw, r.val, c.val + 4, 5, .refl, fun i hi => ⟨_, ?_, hw ⟨i, hi⟩⟩⟩
      simp [OnRay, Window.cell]; omega
  · rintro ⟨d, r, c, n, long, h⟩
    obtain ⟨a, ha, _⟩ := h 0 (by omega)
    obtain ⟨b, hb, _⟩ := h 4 (by omega)
    cases d <;> simp only [OnRay] at ha hb
    · refine ⟨.row ⟨r, by omega⟩ ⟨c, by omega⟩, fun i => ?_⟩
      obtain ⟨p, hp, color⟩ := h i (by omega)
      have e : (Window.row ⟨r, by omega⟩ ⟨c, by omega⟩).cell i = p := by
        simp [OnRay] at hp; simp [Window.cell, Prod.ext_iff, Fin.ext_iff] <;> omega
      rwa [e]
    · refine ⟨.col ⟨r, by omega⟩ ⟨c, by omega⟩, fun i => ?_⟩
      obtain ⟨p, hp, color⟩ := h i (by omega)
      have e : (Window.col ⟨r, by omega⟩ ⟨c, by omega⟩).cell i = p := by
        simp [OnRay] at hp; simp [Window.cell, Prod.ext_iff, Fin.ext_iff] <;> omega
      rwa [e]
    · refine ⟨.downRight ⟨r, by omega⟩ ⟨c, by omega⟩, fun i => ?_⟩
      obtain ⟨p, hp, color⟩ := h i (by omega)
      have e : (Window.downRight ⟨r, by omega⟩ ⟨c, by omega⟩).cell i = p := by
        simp [OnRay] at hp; simp [Window.cell, Prod.ext_iff, Fin.ext_iff] <;> omega
      rwa [e]
    · refine ⟨.downLeft ⟨r, by omega⟩ ⟨c - 4, by omega⟩, fun i => ?_⟩
      obtain ⟨p, hp, color⟩ := h i (by omega)
      have e : (Window.downLeft ⟨r, by omega⟩ ⟨c - 4, by omega⟩).cell i = p := by
        simp [OnRay] at hp; simp [Window.cell, Prod.ext_iff, Fin.ext_iff] <;> omega
      rwa [e]

-- 引理 1。只要棋形和轮走方相同，任何后续规则或策略问题的答案相同。
theorem same_future {P Q : Position} (board : ∀ p, P.board p = Q.board p)
    (turn : P.turn = Q.turn) (future : Position → Prop) : future P ↔ future Q := by
  have eq := funext board
  cases P; cases Q
  simp only at eq turn
  cases eq; cases turn; rfl

-- 引理 2。实际策略树记录黑着，白方节点必须非空且对每个合法白着给出子策略。
inductive Strategy : Position → Nat → Type where
  | finish {X : Board} {d : Nat} (m : Cell) (free : X m = none)
      (win : Five (put X black m) black) : Strategy ⟨X, black⟩ (d+1)
  | play {X : Board} {d : Nat} (m : Cell) (free : X m = none)
      (short : ¬ Five (put X black m) black)
      (child : Strategy ⟨put X black m, white⟩ d) : Strategy ⟨X, black⟩ (d+1)
  | answer {X : Board} {d : Nat} (avail : ∃ p, X p = none)
      (safe : ∀ w, X w = none → ¬ Five (put X white w) white)
      (children : ∀ w, X w = none → Strategy ⟨put X white w, black⟩ d) :
      Strategy ⟨X, white⟩ (d+1)

theorem Strategy.sound {P : Position} {d : Nat} (s : Strategy P d) : BW P d := by
  induction s with
  | finish m free win => rw [BW]; exact ⟨m, free, .inl win⟩
  | play m free short _ ih => rw [BW]; exact ⟨m, free, .inr ⟨short, ih⟩⟩
  | answer avail safe _ ih => rw [BW]; exact ⟨avail, fun w hw => ⟨safe w hw, ih w hw⟩⟩

theorem bw_iff_strategy {P : Position} {d : Nat} : BW P d ↔ Nonempty (Strategy P d) := by
  refine ⟨fun win => ?_, fun ⟨s⟩ => s.sound⟩
  induction d generalizing P with
  | zero => rw [BW] at win; contradiction
  | succ d ih =>
    rcases P with ⟨X, t⟩
    cases t <;> rw [BW] at win
    · obtain ⟨m, free, last | ⟨short, child⟩⟩ := win
      · exact ⟨.finish m free last⟩
      obtain ⟨s⟩ := ih child
      exact ⟨.play m free short s⟩
    · exact ⟨.answer win.1 (fun w hw => (win.2 w hw).1)
        (fun w hw => Classical.choice (ih (win.2 w hw).2))⟩

theorem BW.succ {P : Position} {d : Nat} (win : BW P d) : BW P (d+1) := win.mono (by omega)

-- §8。黑方只能在奇数半步取胜，故偶数界可以减一。
theorem black_even (X : Board) (m : Nat) :
    BW ⟨X, black⟩ (2*m) ↔ BW ⟨X, black⟩ (2*m-1) := by
  refine ⟨fun win => ?_, fun h => h.mono (by omega)⟩
  induction m generalizing X with
  | zero => exact win
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, BW] at win
    rw [show 2*(m+1)-1 = 2*m+1 by omega, BW]
    obtain ⟨p, free, last | ⟨short, tail⟩⟩ := win
    · exact ⟨p, free, .inl last⟩
    rw [BW] at tail
    refine ⟨p, free, .inr ⟨short, ?_⟩⟩
    have pos : 1 ≤ m := by
      obtain ⟨w, hw⟩ := tail.1
      have h := (tail.2 w hw).2
      cases m with
      | zero => rw [Nat.mul_zero, BW] at h; contradiction
      | succ => omega
    have e : 2*m = (2*m-1)+1 := by omega
    rw [e, BW]
    exact ⟨tail.1, fun w hw => ⟨(tail.2 w hw).1, ih _ (tail.2 w hw).2⟩⟩

end Gomoku
