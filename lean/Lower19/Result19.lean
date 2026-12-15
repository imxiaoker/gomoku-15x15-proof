import Lower19.Sound19
import Gomoku.Threats

namespace Lower19
set_option Elab.async false
set_option maxHeartbeats 0

#time theorem checked : verified19 LB.table3 = true := by
  exact decide_eq_true (show LB.check19 LB.table3 = true by native_decide)

end Lower19

theorem lower19 : Lower19.Lower19 := Lower19.sound19 Lower19.checked

theorem lower19_all : Lower19.Lower19All :=
  fun _ le win => lower19 (Gomoku.BW.mono win le)
