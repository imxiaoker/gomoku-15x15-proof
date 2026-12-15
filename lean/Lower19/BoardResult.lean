import Lower19.BoardTransfer
import Lower19.Result19

open Lower19

/-- 辅助防守由已经核验的表给出。实盘白方必须走子，白五不计。 -/
theorem lower19_mb : ∀ B, ¬ BWMB B (empty B) 18 := by
  intro B
  have safe : LB.Safe LB.free LB.PlaneFive 9 [] [] :=
    LB.check19_safe (of_decide_eq_true Lower19.checked)
  exact transfer_mb (P := empty B) (w := []) rfl (by simp [CoversWhite]) safe

theorem lower19_board : ∀ B, ¬ BWB B (empty B) 18 :=
  fun B win => lower19_mb B win.toMB

theorem lower19_plane : ¬ BWB (fun _ => True) (empty (fun _ => True)) 18 :=
  lower19_board _
