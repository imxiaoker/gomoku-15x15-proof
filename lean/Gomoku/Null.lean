import Gomoku.Threats

namespace Gomoku
open Color
variable {X : Board} {m w f : Cell} {R : Cell → Prop} {L : List Cell}

theorem put_comm {p q : Cell} {a b : Color} (h : p ≠ q) :
    put (put X a p) b q = put (put X b q) a p := by
  funext z
  by_cases eq : z = p
  · subst z; rw [put_other h, put_same, put_same]
  · simp [put, eq]

theorem Live.afterWhite (live : Live X) (safe : ¬ HasFP X white) (free : X w = none) :
    Live (put X white w) :=
  ⟨no_enemy_five (by decide) live.1, white_safe live safe free⟩

theorem Live.afterBlack (live : Live X) (free : X m = none) (short : ¬ FP X black m) :
    Live (put X black m) :=
  ⟨fun h => short ((five_iff_fp live.1 free).mp h), no_enemy_five (by decide) live.2⟩

def DoubleFP (X : Board) : Prop :=
  ∃ f, FP X black f ∧ ∃ g, FP X black g ∧ g ≠ f

def SingleFP (X : Board) (f : Cell) : Prop :=
  FP X black f ∧ ∀ p, FP X black p → p = f

-- 推论 7.1。双点保证有合法白着，任何白着之后至少留一个点。
theorem DoubleFP.reply (h : DoubleFP X) (z : Cell) : ∃ p, FP X black p ∧ p ≠ z := by
  obtain ⟨a, ha, b, hb, ne⟩ := h
  by_cases e : a = z
  · exact ⟨b, hb, e ▸ ne⟩
  exact ⟨a, ha, e⟩

theorem IMM_double (live : Live X) (safe : ¬ HasFP X white) (h : DoubleFP X) :
    BW ⟨X, white⟩ 2 := by
  have response := h.reply
  obtain ⟨a, ha, _⟩ := h
  rw [BW]
  exact ⟨⟨a, ha.1⟩, fun z hz => IMM live safe hz (response z)⟩

theorem IMM_single (live : Live X) (safe : ¬ HasFP X white) (h : SingleFP X f)
    (free : X w = none) (miss : w ≠ f) :
    ¬ Five (put X white w) white ∧ BW ⟨put X white w, black⟩ 1 :=
  IMM live safe free ⟨f, h.1, Ne.symm miss⟩

-- 定义 8 (a)–(e)。记录同一时刻的棋形，不能沿用最初的白方四点集。
structure NullStep (X : Board) (m : Cell) : Prop where
  free : X m = none
  forced : ∀ p, FP X white p → p = m
  short : ¬ FP X black m
  threat : HasFP (put X black m) black
  safe : ¬ HasFP (put X black m) white

def relevantStep (X : Board) (m : Cell) (R : Cell → Prop) (p : Cell) : Prop :=
  p = m ∨ F4 X white p ∨ FP (put X black m) black p ∨ R p

-- 定义 8 (f)–(g)。中间的 Fᵢ 恰为 {fᵢ}，末端不挑选子集，保留整个 Fₖ。
-- R 是逐步构造的输出。起点的进行中条件、白无成五点在调用处单独检查。
inductive NullLine : Board → List Cell → (Cell → Prop) → Prop where
  | last {X : Board} {m : Cell} (s : NullStep X m) (many : DoubleFP (put X black m)) :
      NullLine X [m] (relevantStep X m (fun _ => False))
  | more {X : Board} {m f : Cell} {L : List Cell} {R : Cell → Prop} (s : NullStep X m) (one : SingleFP (put X black m) f)
      (tail : NullLine (put (put X black m) white f) L R) :
      NullLine X (m :: L) (relevantStep X m R)

theorem NullLine.nonempty (line : NullLine X L R) : L ≠ [] := by
  cases line <;> simp

theorem NullLine.unique (line : NullLine X L R) {S : Cell → Prop}
    (other : NullLine X L S) : R = S := by
  induction line generalizing S with
  | last s many =>
    cases other with
    | last => rfl
    | more _ _ tail => exact (tail.nonempty rfl).elim
  | @more X m f L R s one tail ih =>
    cases other with
    | last => exact (tail.nonempty rfl).elim
    | @more _ _ g _ T _ alt rest =>
      have e : g = f := one.2 _ alt.1
      subst g
      rw [ih rest]

-- 把最初额外放入的白子推过黑着。在黑着之前用 5.3，之后用 5.1。
private theorem NullStep.transport (s : NullStep X m) (hw : X w = none)
    (live : Live (put X white w)) (out : ¬ relevantStep X m R w) :
    put X white w m = none ∧
    Live (put (put X white w) black m) ∧
    ¬ HasFP (put (put X white w) black m) white ∧
    (∀ p, FP (put X black m) black p → FP (put (put X white w) black m) black p) := by
  have ne : w ≠ m := fun e => out (.inl e)
  have free := (empty_after (X := X) (c := white) (p := m) (q := w)).mpr ⟨s.free, Ne.symm ne⟩
  have outside : ¬ F4 X white w := fun h => out (.inr (.inl h))
  have short : ¬ FP (put X white w) black m :=
    fun h => s.short ((fp_enemy (by decide : white ≠ black) hw).mp h).1
  refine ⟨free, live.afterBlack free short, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    obtain ⟨prev, diff⟩ := (fp_enemy (by decide : black ≠ white) free).mp hp
    exact diff (s.forced p (fp_outside_four hw outside prev))
  · intro p hp
    rw [put_comm ne]
    apply hp.keep (empty_after.mpr ⟨hw, ne⟩)
    intro e
    subst p
    exact out (.inr (.inr (.inl hp)))

private theorem NullLine.play (line : NullLine X L R) (hw : X w = none)
    (live : Live (put X white w)) (out : ¬ R w) :
    BW ⟨put X white w, black⟩ (2 * L.length + 1) := by
  induction line with
  | @last X m s many =>
    obtain ⟨free, ly, safe, keep⟩ := s.transport hw live out
    obtain ⟨a, ha, b, hb, ne⟩ := many
    rw [BW]
    exact ⟨m, free, .inr ⟨ly.1, IMM_double ly safe ⟨a, keep _ ha, b, keep _ hb, ne⟩⟩⟩
  | @more X m f L R s one tail ih =>
    obtain ⟨free, ly, safe, keep⟩ := s.transport hw live out
    have hf := keep _ one.1
    have wm : w ≠ m := fun h => out (.inl h)
    have wf : w ≠ f := by
      intro h
      apply out
      exact .inr (.inr (.inl (h.symm ▸ one.1)))
    rw [List.length_cons, show 2 * (L.length + 1) + 1 = (2 * L.length + 1) + 1 + 1 by omega, BW]
    refine ⟨m, free, .inr ⟨ly.1, ?_⟩⟩
    rw [BW]
    refine ⟨⟨f, hf.1⟩, fun z hz => ?_⟩
    by_cases block : z = f
    · subst z
      have lz := ly.afterWhite safe hz
      refine ⟨lz.2, ?_⟩
      rw [put_comm wm, put_comm wf] at lz ⊢
      exact ih (empty_after.mpr ⟨empty_after.mpr ⟨hw, wm⟩, wf⟩) lz
        (fun h => out (.inr (.inr (.inr h))))
    · obtain ⟨no, fast⟩ := IMM ly safe hz ⟨f, hf, Ne.symm block⟩
      exact ⟨no, fast.mono (by omega)⟩

-- 规则文档引理 11，论文引理 5。预算从白方已在 w 落子之后开始。
theorem NULL (live : Live X) (safe : ¬ HasFP X white) (line : NullLine X L R)
    (hw : X w = none) (out : ¬ R w) :
    ¬ Five (put X white w) white ∧ BW ⟨put X white w, black⟩ (2 * L.length + 1) :=
  let h := live.afterWhite safe hw
  ⟨h.2, line.play hw h out⟩

end Gomoku
