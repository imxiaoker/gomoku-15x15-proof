import Gomoku.Null
import Gomoku.VCF

namespace Gomoku
open Color
variable {X : Board} {w : Cell} {L : List Cell} {R : Cell → Prop} {β : Int} {cap : Nat}

-- 定义 4 的整数接口。只在解释 BW 时转换，父子预算的加减、比较先在整数中完成。
def BWz (P : Position) (b : Int) : Prop := BW P b.toNat

theorem BWz.pos {P : Position} (win : BWz P β) : 1 ≤ β := by
  by_cases h : 1 ≤ β
  · exact h
  unfold BWz at win
  rw [show β.toNat = 0 by omega, BW] at win
  contradiction

theorem BWz.mono {P : Position} {b : Int} (win : BWz P β) (h : β ≤ b) : BWz P b :=
  BW.mono win (by omega)

theorem BWz.whiteTurn (openSq : ∃ v, X v = none)
    (all : ∀ v, X v = none →
       ¬ Five (put X white v) white ∧ BWz ⟨put X white v, black⟩ (β - 1)) :
    BWz ⟨X, white⟩ β := by
  obtain ⟨p, hp⟩ := openSq
  have pos := (all p hp).2.pos
  unfold BWz
  rw [show β.toNat = (β - 1).toNat + 1 by omega, BW]
  exact ⟨⟨p, hp⟩, all⟩

theorem BWz.blackTurn {m : Cell} (free : X m = none) (pos : 1 ≤ β)
    (step : Five (put X black m) black ∨
      (¬ Five (put X black m) black ∧ BWz ⟨put X black m, white⟩ (β - 1))) :
    BWz ⟨X, black⟩ β := by
  unfold BWz
  rw [show β.toNat = (β - 1).toNat + 1 by omega, BW]
  exact ⟨m, free, step⟩

-- 对应 W1。无弃权线与有弃权线分开，空序列不会覆盖任何白着。
def LineOK (X : Board) (L : List Cell) (β : Int) (R : Cell → Prop) : Prop :=
  (L = [] ∧ R = fun _ => False) ∨
  (NullLine X L R ∧ 2 * (L.length : Int) + 2 ≤ β)

def vcfDepth (β : Int) (cap : Nat) : Nat := min (β / 2).toNat cap

theorem vcfDepth.bound (h : 1 ≤ vcfDepth β cap) :
    2 * (vcfDepth β cap : Int) ≤ β := by
  unfold vcfDepth at *
  omega

-- 定义 9 (i)–(iii)，也供证书白方部分使用。
def Basic (X : Board) (w : Cell) (L : List Cell) (R : Cell → Prop) (β : Int) (cap : Nat) : Prop :=
  (2 ≤ β ∧ ∃ p, FP X black p ∧ p ≠ w) ∨
  (L ≠ [] ∧ ¬ R w) ∨
  (2 ≤ vcfDepth β cap ∧ VCF (put X white w) (vcfDepth β cap))

theorem Basic.sound (live : Live X) (safe : ¬ HasFP X white)
    (free : X w = none) (line : LineOK X L β R) (cov : Basic X w L R β cap) :
    BWz ⟨put X white w, black⟩ (β - 1) := by
  rcases cov with ⟨pos, rem⟩ | ⟨ne, out⟩ | ⟨k, vcf⟩
  · exact (IMM live safe free rem).2.mono (by omega)
  · rcases line with ⟨nil, _⟩ | ⟨trace, bound⟩
    · exact (ne nil).elim
    exact (NULL live safe trace free out).2.mono (by omega)
  · have le := vcfDepth.bound (β := β) (cap := cap) (by omega)
    exact (VCF_sound (live.afterWhite safe free) vcf).mono (by omega)

-- 定义 9。语法限制独立检查，未尝试的子模板也不能越界。
inductive Template where
  | mk (move : Cell) (line : List Cell) (children : List Template)
  deriving Repr

def Template.Valid : Nat → Template → Prop
  | 0, _ => False
  | depth + 1, .mk _ L S =>
      L.length ≤ 32 ∧ S.length ≤ 4 ∧ ∀ t ∈ S, Template.Valid depth t

-- depth 是允许的剩余模板层数，最外层为 4。预算 β 从白落 w 之前起算。
def DEFOK (cap : Nat) : Nat → Board → Cell → Template → Int → Prop
  | 0, _, _, _, _ => False
  | depth + 1, Q, w, .mk d L S, β =>
    2 ≤ β ∧ d ≠ w ∧ Q d = none ∧
    (let X := put Q white w
     let Y := put X black d
     let γ := β - 2
     FP X black d ∨
      (¬ FP X black d ∧ ¬ HasFP Y white ∧ (∃ v, Y v = none) ∧
       ∃ R, LineOK Y L γ R ∧ ∀ v, Y v = none →
         Basic Y v L R γ cap ∨ ∃ t ∈ S, DEFOK cap depth Y v t γ))

-- 引理 12 / 论文引理 20。对深度归纳，模板子树均从当前实际棋形重新解释。
-- 证明对任意有限深度成立，因而无需把语法检查加入定理假设。
theorem DEF {depth : Nat} {T : Template} (live : Live X) (safe : ¬ HasFP X white)
    (free : X w = none) (ok : DEFOK cap depth X w T β) :
    ¬ Five (put X white w) white ∧ BWz ⟨put X white w, black⟩ (β - 1) := by
  induction depth generalizing X w β T with
  | zero => rw [DEFOK] at ok; contradiction
  | succ depth ih =>
    cases T with
    | mk d L S =>
      rw [DEFOK] at ok
      obtain ⟨pos, diff, emp, body⟩ := ok
      have lx := live.afterWhite safe free
      have hd : put X white w d = none := empty_after.mpr ⟨emp, diff⟩
      refine ⟨lx.2, BWz.blackTurn hd (by omega) ?_⟩
      rcases body with fp | ⟨short, good, avail, R, line, all⟩
      · exact .inl fp.finish
      have ly := lx.afterBlack hd short
      refine .inr ⟨ly.1, ?_⟩
      rw [show β - 1 - 1 = β - 2 by omega]
      apply BWz.whiteTurn avail
      intro v hv
      rcases all v hv with basic | ⟨sub, _, subok⟩
      · exact ⟨white_safe ly good hv, Basic.sound ly good hv line basic⟩
      · exact ih ly good hv subok

end Gomoku
