import Gomoku.Search

namespace Gomoku.GKPC
open Color

variable {x : Packed} {X : Board} {p : Cell} {c : Color} {L : List Cell}
    {m : Nat} {R : Cell → Prop} {β : Int}

theorem zero_iff (h : Marks m R) : m = 0 ↔ ¬ ∃ p, R p := by
  have := marked_exists h
  exact ⟨fun e yes => this.mpr yes e, fun no => by
    by_cases e : m = 0
    · exact e
    exact (no (this.mp e)).elim⟩

theorem fp_zero (h : Models x X) (c : Color) : x.fp c = 0 ↔ ¬ HasFP X c :=
  zero_iff (h.fp c)

theorem except_ok (h : Marks m R) (p : Cell) :
    minus m (bit p) ≠ 0 ↔ ∃ q, R q ∧ q ≠ p := marked_exists (h.diff (singleton p))

theorem forced_ok (h : Marks m R) (p : Cell) :
    minus m (bit p) = 0 ↔ ∀ q, R q → q = p := by
  rw [zero_iff (h.diff (singleton p))]
  simp

@[inline] def stepGood (x y : Packed) (p : Cell) (f : Nat) : Bool :=
  has x.free p && (minus (x.fp white) (bit p) == 0) && !has (x.fp black) p &&
  (f != 0) && (y.fp white == 0)

theorem step_ok (h : Models x X) (p : Cell) :
    stepGood x (x.add black p) p ((x.add black p).fp black) = true ↔ NullStep X p := by
  simp only [stepGood, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    has_iff h.free, forced_ok (h.fp white)]
  by_cases e : X p = none
  · have y := h.add e black
    have nf : (!has (x.fp black) p) = true ↔ ¬ FP X black p := by
      rw [← has_iff (h.fp black)]
      cases has (x.fp black) p <;> decide
    have pos : (x.add black p).fp black ≠ 0 ↔ HasFP (put X black p) black :=
      marked_exists (y.fp black)
    simp only [e, true_and, nf, fp_zero y white, pos]
    exact ⟨fun ⟨⟨⟨a,b⟩,d⟩,g⟩ => ⟨e,a,b,d,g⟩, fun s => ⟨⟨⟨s.forced,s.short⟩,s.threat⟩,s.safe⟩⟩
  · simp only [e, false_and, false_iff]; exact fun s => e s.free

@[inline] def region (x : Packed) (p : Cell) (f tail : Nat) :=
  bit p ||| (x.four white ||| (f ||| tail))

theorem region_ok (h : Models x X) (free : X p = none) (rest : Marks m R) :
    Marks (region x p ((x.add black p).fp black) m) (relevantStep X p R) :=
  (singleton p).union ((h.four white).union (((h.add free black).fp black).union rest))

def evalLine : List Cell → Packed → Option Nat
  | [], _ => none
  | p::ps, x =>
    let y := x.add black p
    let f := y.fp black
    if stepGood x y p f then
      match classify f with
      | .zero => none
      | .many => if ps.isEmpty then some (region x p f 0) else none
      | .one q => (evalLine ps (y.add white q)).map (region x p f)
    else none

-- 整条线逐步验证，不能以初始局面里的白四点代替递归层里的白四点。
theorem evalLine_sound (h : Models x X) (got : evalLine L x = some m) :
    ∃ R, NullLine X L R ∧ Marks m R := by
  induction L generalizing X x m with
  | nil => rw [evalLine] at got; contradiction
  | cons p ps ih =>
    rw [evalLine] at got
    split at got
    · rename_i good
      have s := (step_ok h p).mp good
      have y := h.add s.free black
      have kind := classify_ok (y.fp black)
      cases k : classify ((x.add black p).fp black) <;> rw [k] at got kind
      · contradiction
      · rename_i q
        change SingleFP _ q at kind
        obtain ⟨t, sub, result⟩ := Option.map_eq_some_iff.mp got
        obtain ⟨S, trace, rest⟩ := ih (y.add kind.1.1 white) sub
        subst m
        exact ⟨_, .more s kind trace, region_ok h s.free rest⟩
      · change DoubleFP _ at kind
        cases ps with
        | nil =>
          cases got
          exact ⟨_, .last s kind, region_ok h s.free Codes.zero⟩
        | cons => simp at got
    · contradiction

theorem evalLine_complete (h : Models x X) (t : NullLine X L R) :
    ∃ m, evalLine L x = some m ∧ Marks m R := by
  induction t generalizing x with
  | @last X p s many =>
    have y := h.add s.free black
    have kind := classify_ok (y.fp black)
    rw [evalLine]
    rw [ite_eq_left ((step_ok h p).mpr s)]
    cases k : classify ((x.add black p).fp black) <;> rw [k, AsSize] at kind
    · exact (kind s.threat).elim
    · exact (Single_not_double kind many).elim
    · exact ⟨_, rfl, region_ok h s.free Codes.zero⟩
  | @more X p f L R s one tail ih =>
    have y := h.add s.free black
    have kind := classify_ok (y.fp black)
    rw [evalLine]
    rw [ite_eq_left ((step_ok h p).mpr s)]
    cases k : classify ((x.add black p).fp black) <;> rw [k, AsSize] at kind
    · exact (kind s.threat).elim
    · rename_i q
      have eq := one.2 q kind.1
      subst q
      obtain ⟨m, hit, reg⟩ := ih (y.add one.1.1 white)
      simp only [hit, Option.map_some]
      exact ⟨_, rfl, region_ok h s.free reg⟩
    · exact (Single_not_double one kind).elim

def checkLine (L : List Cell) (x : Packed) (β : Int) : Option Nat :=
  if L.isEmpty then some 0
  else if 2 * (L.length : Int) + 2 ≤ β then evalLine L x else none

theorem checkLine_sound (h : Models x X) (got : checkLine L x β = some m) :
    ∃ R, LineOK X L β R ∧ Marks m R := by
  unfold checkLine at got
  split at got
  · rename_i e
    cases got
    exact ⟨_, .inl ⟨List.isEmpty_iff.mp e, rfl⟩, Codes.zero⟩
  split at got
  · rename_i le
    obtain ⟨S, trace, rep⟩ := evalLine_sound h got
    exact ⟨S, .inr ⟨trace,le⟩, rep⟩
  contradiction

theorem checkLine_complete (h : Models x X) (ok : LineOK X L β R) :
    ∃ m, checkLine L x β = some m ∧ Marks m R := by
  rcases ok with ⟨rfl,rfl⟩ | ⟨line, le⟩
  · exact ⟨0,rfl,Codes.zero⟩
  simpa [checkLine, le, line.nonempty] using evalLine_complete h line

end Gomoku.GKPC
