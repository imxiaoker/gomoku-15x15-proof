import Gomoku.Spec

namespace Gomoku

private def grid {a b : Nat} (mk : Fin a → Fin b → Window) : List Window :=
  (List.finRange a).flatMap fun r => (List.finRange b).map (mk r)

def windows : List Window :=
  grid .row ++ grid .col ++ grid .downRight ++ grid .downLeft

theorem window_count : windows.length = 572 := by decide +kernel

theorem mem_windows (w : Window) : w ∈ windows := by
  cases w <;> simp [windows, grid]

theorem cell_injective (w : Window) {i j : Fin 5} (h : w.cell i = w.cell j) : i = j := by
  cases w <;> simp [Window.cell, Fin.ext_iff] at h <;> omega

-- 不同窗口有不同的首尾点。
theorem window_endpoints {u v : Window}
    (h : u.cell 0 = v.cell 0) (k : u.cell 4 = v.cell 4) : u = v := by
  cases u <;> cases v <;> simp [Window.cell, Fin.ext_iff] at h k ⊢ <;> omega


private theorem grid_nodup {a b : Nat} (mk : Fin a → Fin b → Window)
    (inj : ∀ r c s d, mk r c = mk s d → r = s ∧ c = d) : (grid mk).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro r _
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange b).imp fun {c d} h e => h (inj r c r d e).2
  · apply (List.nodup_finRange a).imp
    intro r s h x hx y hy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hy
    exact fun e => h (inj r c s d e).1

theorem windows_nodup : windows.Nodup := by
  have h₁ := grid_nodup .row (by simp)
  have h₂ := grid_nodup .col (by simp)
  have h₃ := grid_nodup .downRight (by simp)
  have h₄ := grid_nodup .downLeft (by simp)
  simp only [windows, List.nodup_append, h₁, h₂, h₃, h₄, true_and]
  simp [grid]
  grind

end Gomoku
