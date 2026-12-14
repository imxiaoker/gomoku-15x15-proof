import Gomoku.Threats

namespace Gomoku
open Color
variable {X : Board} {k : Nat}

-- 论文 §4.1 定义 4，规则文档定义 7。白有成五点时只选白成五点。
def Candidate (X : Board) (m : Cell) : Prop :=
  FP X white m ∨ (¬ HasFP X white ∧ F4 X black m)

theorem Candidate.free {m : Cell} (h : Candidate X m) : X m = none :=
  h.elim (fun fp => fp.1) (fun alt => alt.2.1)

-- 参数为棋形，约定轮黑。f 见证非空，第二个点 g 或唯一挡点的递归分支二选一。
def VCF : Board → Nat → Prop
  | _, 0 => False
  | X, k + 1 =>
    HasFP X black ∨
    (¬ HasFP X black ∧ 1 ≤ k ∧ ∃ m, Candidate X m ∧
      let Y := put X black m
      ¬ HasFP Y white ∧ ∃ f, FP Y black f ∧
        ((∃ g, FP Y black g ∧ g ≠ f) ∨
         ((∀ g, FP Y black g → g = f) ∧ VCF (put Y white f) k)))

-- 规则文档引理 9。
theorem VCF.mono (h : VCF X k) : VCF X (k + 1) := by
  induction k generalizing X with
  | zero => rw [VCF] at h; contradiction
  | succ k ih =>
    rw [VCF] at h ⊢
    rcases h with win | ⟨no, pos, m, cand, safe, f, fp, tail⟩
    · exact .inl win
    refine .inr ⟨no, by omega, m, cand, safe, f, fp, ?_⟩
    exact tail.imp_right fun ⟨unique, sub⟩ => ⟨unique, ih sub⟩

-- 规则文档引理 10，论文附录 A 引理 17。k 计黑子，BW 计双方落子。
theorem VCF_sound (live : Live X) (h : VCF X k) :
    BW ⟨X, black⟩ (2 * k - 1) := by
  induction k generalizing X with
  | zero => rw [VCF] at h; contradiction
  | succ k ih =>
    rw [VCF] at h
    rcases h with win | ⟨no, pos, m, cand, safe, f, fp, tail⟩
    · exact (BW.finish (d := 0) win).mono (by omega)
    let Y := put X black m
    have notYet : ¬ Five Y black :=
      fun five => no ⟨m, (five_iff_fp live.1 cand.free).mp five⟩
    have ly : Live Y := ⟨notYet, no_enemy_five (by decide) live.2⟩
    have budget : 2 * (k + 1) - 1 = (2 * k - 1) + 1 + 1 := by omega
    rw [budget, BW]
    refine ⟨m, cand.free, .inr ⟨notYet, ?_⟩⟩
    rw [BW]
    refine ⟨⟨f, fp.1⟩, fun w hw => ?_⟩
    -- 没有挡 f 时，黑在 f 成五。
    by_cases block : w = f
    · subst w
      rcases tail with ⟨g, hg, different⟩ | ⟨_, sub⟩
      · -- 双成五点。白挡 f 还留下 g。
        obtain ⟨nw, fast⟩ := IMM ly safe hw ⟨g, hg, different⟩
        exact ⟨nw, fast.mono (by omega)⟩
      · -- 唯一挡点。确认白未成五且没有替黑添五，再用归纳假设。
        have nw := white_safe ly safe hw
        have next : Live (put Y white f) :=
          ⟨no_enemy_five (by decide) ly.1, nw⟩
        exact ⟨nw, ih next sub⟩
    · obtain ⟨nw, fast⟩ := IMM ly safe hw ⟨f, fp, Ne.symm block⟩
      exact ⟨nw, fast.mono (by omega)⟩

end Gomoku
