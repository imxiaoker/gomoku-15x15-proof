import Gomoku.Checker
import Bench.Embed

namespace Classes.H12
open Gomoku Gomoku.GKPC
set_option Elab.async false
set_option maxHeartbeats 0

#time def cert : ByteArray := gkpc% "../data/H12.gkpc"

#time theorem checked : verifiedCheck (3, 7) cert = true := by
  exact decide_eq_true (show checkClass (3, 7) cert = true by native_decide)

theorem bound : ∃ d, d ≤ 31 ∧ BW (classRoot (3, 7)) d :=
  verifiedClass_bound checked

end Classes.H12
