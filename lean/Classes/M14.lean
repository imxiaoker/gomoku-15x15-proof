import Gomoku.Checker
import Bench.Embed

namespace Classes.M14
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/M14.gkpc"

#time theorem checked : verifiedCheck (1, 12) cert = true := by
  exact decide_eq_true (show checkClass (1, 12) cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot (1, 12)) d :=
  verifiedClass_bound checked

end Classes.M14
