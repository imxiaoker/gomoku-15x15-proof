import Gomoku.Checker
import Bench.Embed

namespace Classes.N15
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/N15.gkpc"

#time theorem checked : verifiedCheck (0, 13) cert = true := by
  exact decide_eq_true (show checkClass (0, 13) cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot (0, 13)) d :=
  verifiedClass_bound checked

end Classes.N15
