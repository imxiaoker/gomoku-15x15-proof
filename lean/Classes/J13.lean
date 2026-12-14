import Gomoku.Checker
import Bench.Embed

namespace Classes.J13
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/J13.gkpc"

#time theorem checked : verifiedCheck (2, 9) cert = true := by
  exact decide_eq_true (show checkClass (2, 9) cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot (2, 9)) d :=
  verifiedClass_bound checked

end Classes.J13
