import Gomoku.Checker
import Bench.Embed

namespace Classes.I10
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/I10.gkpc"

#time theorem checked : verifiedCheck (5, 8) cert = true := by
  exact decide_eq_true (show checkClass (5, 8) cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot (5, 8)) d :=
  verifiedClass_bound checked

end Classes.I10
