import Gomoku.Checker
import Bench.Embed

namespace Classes.K15
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/K15.gkpc"

#time theorem checked : verifiedCheck (0, 10) cert = true := by
  exact decide_eq_true (show checkClass (0, 10) cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot (0, 10)) d :=
  verifiedClass_bound checked

end Classes.K15
