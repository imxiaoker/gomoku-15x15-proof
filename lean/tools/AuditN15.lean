import ClassAudit
import Classes.N15

set_option maxHeartbeats 0 in
run_cmd ClassAudit.run (some (0, 13))

#print axioms Classes.N15.checked
#print axioms Classes.N15.bound
