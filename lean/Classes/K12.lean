import Gomoku.Checker
import Bench.Embed

namespace Classes.K12
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/K12.gkpc"

#time theorem checked : verifiedCheck (3, 10) cert = true := by
  exact decide_eq_true (show checkClass (3, 10) cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot (3, 10)) d :=
  verifiedClass_bound checked

end Classes.K12
