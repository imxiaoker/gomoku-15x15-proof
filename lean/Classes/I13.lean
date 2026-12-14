import Gomoku.Checker
import Bench.Embed

namespace Classes.I13
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/I13.gkpc"

#time theorem checked : verifiedCheck (2, 8) cert = true := by
  exact decide_eq_true (show checkClass (2, 8) cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot (2, 8)) d :=
  verifiedClass_bound checked

end Classes.I13
