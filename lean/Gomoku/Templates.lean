import Gomoku.Cover

namespace Gomoku.GKPC
open Color
variable {x : Packed} {X : Board} {β : Int} {cap : Nat} {p : Cell}

-- 深度严格减少。每次调用都从当前棋形重新加白子、走模板黑着、重放子线。
def replay (cap : Nat) : Nat → Packed → Cell → Int → Template → Test
  | 0, _, _, _, _ => answer false
  | depth+1, x, w, β, .mk d L S =>
    if 2 ≤ β ∧ d ≠ w ∧ has x.free d = true then
      let a := x.add white w
      if has (a.fp black) d then answer true else
      let y := a.add black d
      if y.fp white = 0 ∧ y.free ≠ 0 then
        resolve y cap (β-2) L 0 (fun v => trySome (replay cap depth y v (β-2)) S)
      else answer false
    else answer false

theorem replay_ok {depth : Nat} {T : Template} (h : Models x X) (free : X p = none) :
    Solves (replay cap depth x p β T) (DEFOK cap depth X p T β) := by
  induction depth generalizing X x p β T with
  | zero => rw [replay, DEFOK]; exact no id
  | succ depth ih =>
    cases T with
    | mk d L S =>
      rw [replay, DEFOK]
      by_cases start : 2 ≤ β ∧ d ≠ p ∧ X d = none
      · have test : 2 ≤ β ∧ d ≠ p ∧ has x.free d = true :=
          ⟨start.1,start.2.1,(has_iff h.free d).mpr start.2.2⟩
        rw [ite_eq_left test]
        have ha := h.add free white
        have legal : put X white p d = none := empty_after.mpr ⟨start.2.2,start.2.1⟩
        have hy := ha.add legal black
        by_cases fp : FP (put X white p) black d
        · simp only [has_iff (ha.fp black), fp, ↓reduceIte]
          exact yes ⟨start.1,start.2.1,start.2.2,.inl trivial⟩
        simp only [has_iff (ha.fp black), fp, ↓reduceIte, false_or, not_false_eq_true,
          true_and, start.1, ne_eq, start.2.1, start.2.2]
        have nonempty := marked_exists hy.free
        by_cases ok : ¬ HasFP (put (put X white p) black d) white ∧
            ∃ v, put (put X white p) black d v = none
        · have testGoal : ((x.add white p).add black d).fp white = 0 ∧
              ((x.add white p).add black d).free ≠ 0 := ⟨(fp_zero hy _).mpr ok.1, nonempty.mpr ok.2⟩
          rw [ite_eq_left testGoal]
          let Y := put (put X white p) black d
          let y := (x.add white p).add black d
          let n := fun v => ∃ t ∈ S, DEFOK cap depth Y v t (β-2)
          have recTest (v) (hv : Y v = none) :
              Solves (trySome (replay cap depth y v (β-2)) S) (n v) :=
            trySome_ok fun _ _ => ih hy hv
          apply (resolve_ok (cap:=cap) (β:=β-2) (L:=L) hy
            (show Marks 0 (fun _ => False) from Codes.zero) recTest).congr
          simp only [Resolves, ok.1, ok.2, not_false_eq_true, true_implies, true_and, n, Y]
        · have failed : ¬ (((x.add white p).add black d).fp white = 0 ∧
              ((x.add white p).add black d).free ≠ 0) := fun a => ok ⟨(fp_zero hy _).mp a.1,nonempty.mp a.2⟩
          rw [ite_eq_right failed]
          exact no fun a => ok ⟨a.1,a.2.1⟩
      · have fail : ¬ (2 ≤ β ∧ d ≠ p ∧ has x.free d = true) :=
          fun a => start ⟨a.1,a.2.1,(has_iff h.free _).mp a.2.2⟩
        rw [ite_eq_right fail]
        exact no fun a => start ⟨a.1,a.2.1,a.2.2.1⟩

def checkWhite (x : Packed) (cap : Nat) (β : Int) (W : WhitePart) : Test :=
  if x.free ≠ 0 ∧ x.fp white = 0 ∧ W.replies.all (fun e => has x.free e.1) = true then
    resolve x cap β W.line (bitsOf (W.replies.map Prod.fst))
      (fun p => trySome (replay cap 4 x p β) W.templates)
  else answer false

theorem checkWhite_ok {W : WhitePart} (h : Models x X) :
    Solves (checkWhite x cap β W) (WhiteOK cap X β W) := by
  let E := fun p => ∃ r, (p,r) ∈ W.replies
  have mask : Marks (bitsOf (W.replies.map Prod.fst)) E := by
    apply (bitsOf_ok _).congr
    intro p
    simp [List.mem_map, E, Prod.exists]
  unfold checkWhite
  have all : W.replies.all (fun e => has x.free e.1) = true ↔
      ∀ e ∈ W.replies, X e.1 = none := by
    simp only [List.all_eq_true, has_iff h.free]
  split
  · rename_i pass
    obtain ⟨avail, safe, emptyPts⟩ := pass
    apply (resolve_ok (cap:=cap) (β:=β) (L:=W.line)
      (N:=fun v => ∃ t ∈ W.templates, DEFOK cap 4 X v t β) h mask
      (fun v hv => trySome_ok fun t _ => replay_ok h hv)).congr
    constructor
    · rintro ⟨R,line,cov⟩
      exact ⟨(marked_exists h.free).mp avail, (fp_zero h _).mp safe,
        all.mp emptyPts, R, line, fun p hp notEx => cov p hp (fun ⟨r,e⟩ => notEx r e)⟩
    · intro pass
      obtain ⟨R,line,cov⟩ := pass.lineAndCover
      exact ⟨R,line,fun p hp notEx => cov p hp (fun r e => notEx ⟨r,e⟩)⟩
  · rename_i failed
    exact no fun a => failed ⟨(marked_exists h.free).mpr a.available,
      (fp_zero h _).mpr a.safe, all.mpr a.explicitFree⟩

end Gomoku.GKPC
