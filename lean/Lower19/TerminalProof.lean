import Lower19.ReqExec
import LowerCore.Backward
import LowerCore.End

/-! §6.2。两类终端要求均出现在原始表中。下述证明只使用枚举的覆盖方向。 -/
namespace LB
open ReqBuild

namespace Terminal

private def Keeps (s t : ReqTable) : Prop := ∀ a h, Row s a h → Row t a h

private theorem keep_fold {α : Type} {f : ReqTable → α → ReqTable}
    {t : ReqTable} {xs : List α} (step : ∀ s i, Keeps s (f s i)) :
    Keeps t (xs.foldl f t) := by
  induction xs generalizing t with
  | nil => exact fun _ _ r => r
  | cons i is ih =>
    exact fun a h r => ih a h (step t i a h r)

private theorem row_fold {α : Type} {f : ReqTable → α → ReqTable}
    {t : ReqTable} {xs : List α} {i : α} {a h : PS}
    (step : ∀ s j, Keeps s (f s j)) (hi : i ∈ xs) (row : ∀ s, Row (f s i) a h) :
    Row (xs.foldl f t) a h := by
  induction xs generalizing t with
  | nil => contradiction
  | cons j js ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hi with rfl | hj
    · exact keep_fold step a h (row t)
    exact ih hj

private theorem keep_add (t : ReqTable) (a h : PS) : Keeps t (addTerminal t a h) := by
  intro b g old
  unfold addTerminal
  dsimp only
  split
  · exact old
  unfold Row
  rw [Std.HashMap.getD_insert]
  split
  · rename_i e
    rw [← beq_iff_eq.mp e] at old
    exact List.mem_cons_of_mem _ old
  · exact old

private theorem row_add (t : ReqTable) (a h : PS) :
    Row (addTerminal t a h) (norm a) (untr h (anchor a)) := by
  unfold Row addTerminal
  dsimp only
  split
  · rename_i e
    exact List.contains_iff_mem.mp e
  · rw [Std.HashMap.getD_insert_self]
    exact List.mem_cons_self

private theorem keep_pairs (t : ReqTable) (l r : PS) : Keeps t (addPairs t l r) := by
  unfold addPairs
  apply keep_fold
  intro s b
  apply keep_fold
  intro u c
  split
  · exact fun _ _ row => row
  exact keep_add _ _ _

private theorem keep_right (t : ReqTable) (l : PS) :
    Keeps t (windows.foldl (fun s r => addPairs s l r) t) :=
  keep_fold (fun s r => keep_pairs s l r)

private theorem row_four {l : PS} (hl : l ∈ windows) :
    Row terminalRaw (norm (diff l [O])) (untr [O] (anchor (diff l [O]))) := by
  unfold terminalRaw
  apply keep_fold keep_right
  exact row_fold (fun t _ => keep_add t _ _) hl (fun t => row_add t _ _)

private theorem row_pair {l r : PS} {b c : Pt} (hl : l ∈ windows) (hr : r ∈ windows)
    (hb : b ∈ l) (hc : c ∈ r) (bo : b ≠ O) (co : c ≠ O) (bc : b ≠ c)
    (cl : c ∉ l) (br : b ∉ r) :
    let h := sortPts [O, b, c]
    let a := diff (union l r) h
    Row terminalRaw (norm a) (untr h (anchor a)) := by
  dsimp only
  unfold terminalRaw
  apply row_fold keep_right hl
  intro t
  apply row_fold (fun s q => keep_pairs s l q) hr
  intro s
  unfold addPairs
  have keep (b : Pt) (u : ReqTable) (c : Pt) : Keeps u
      (if b == O || c == O || b == c || l.contains c || r.contains b then u
       else
         let h := sortPts [O, b, c]
         addTerminal u (diff (union l r) h) h) := by
    split
    · exact fun _ _ row => row
    exact keep_add _ _ _
  apply row_fold (fun _ q => keep_fold (keep q)) hb
  intro u
  apply row_fold (keep b) hc
  intro v
  simp only [bo, co, bc, cl, br, List.contains_iff_mem, beq_iff_eq, Bool.or_eq_true,
    or_self, ↓reduceIte]
  exact row_add _ _ _

-- 以任一指定窗点为原点，得到枚举中某方向和某槽位对应的窗。
theorem centered {l : PS} {a : Pt} (hl : PlaneWindow l) (ha : a ∈ l) :
    untr l a ∈ windows := by
  obtain ⟨s, d, hd, rfl⟩ := hl
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  have dir : d ∈ dirs := by simpa [dirs, LineDir] using hd
  refine List.mem_flatMap.mpr ⟨d, dir, List.mem_map.mpr ⟨i, hi, ?_⟩⟩
  unfold centeredWindow untr planeLine
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, linePt, minus, Int.ofNat_eq_natCast, Int.sub_mul,
    Int.add_sub_add_left]

variable {x w : PS}

-- 黑支撑和白条件在写表时减去的锚点必须同时加回。
private theorem hit {a h : PS} (holds : Holds terminalRaw x w)
    (row : Row terminalRaw (norm a) (untr h (anchor a))) (p : Pt)
    (active : tr a p ⊆ x) : Hits (tr h p) w := by
  have r := holds _ _ (plus (anchor a) p) row
  rw [Back.tr_comp, tr_norm, Back.tr_comp, tr_untr] at r
  exact r active

private theorem zero_iff (p a : Pt) : minus p a = O ↔ p = a := by
  rw [← minus_self a, minus_eq_minus]

theorem fours (holds : Holds terminalRaw x w) : FoursBlocked x w := by
  intro l hl a ha rest
  have active : tr (diff (untr l a) [O]) a ⊆ x := by
    intro z hz
    simp [zero_iff] at hz
    exact rest z hz.1 hz.2
  obtain ⟨p, hp, pw⟩ := hit holds (row_four (centered hl ha)) a active
  simp [zero_iff] at hp
  exact hp ▸ pw

theorem unique (holds : Holds terminalRaw x w) (a b c : Pt)
    (left : GapPair x w a b) (right : GapPair x w a c) : b = c := by
  apply Classical.byContradiction
  intro bc
  obtain ⟨l, hl, al, bl, blackL⟩ := left.window
  obtain ⟨r, hr, ar, cr, blackR⟩ := right.window
  have cl : c ∉ l := fun h => right.bx (blackL c h right.ne.symm (Ne.symm bc))
  have br : b ∉ r := fun h => left.bx (blackR b h left.ne.symm bc)
  have row := row_pair (b := minus b a) (c := minus c a) (centered hl al) (centered hr ar)
    (by simpa using bl) (by simpa using cr)
    (by simpa [zero_iff] using left.ne.symm) (by simpa [zero_iff] using right.ne.symm)
    (by simpa using bc) (by simpa using cl) (by simpa using br)
  have active :
      tr (diff (union (untr l a) (untr r a)) (sortPts [O, minus b a, minus c a])) a ⊆ x := by
    intro z hz
    simp [zero_iff] at hz
    rcases hz with ⟨h | h, na, nb, nc⟩
    · exact blackL z h na nb
    · exact blackR z h na nc
  obtain ⟨p, hp, pw⟩ := hit holds row a active
  simp [zero_iff] at hp
  rcases hp with rfl | rfl | rfl
  · exact left.aw pw
  · exact left.bw pw
  · exact right.bw pw

end Terminal

theorem terminal_no_five {x w : PS} (sep : Sep x w) (h : Holds terminalRaw x w) :
    ¬ PlaneFive x := (Terminal.fours h).no_five sep

theorem terminal_safe {x w : PS} (sep : Sep x w) (h : Holds terminalRaw x w) :
    Safe free PlaneFive 2 x w := lb_end sep (Terminal.fours h) (Terminal.unique h)

end LB
