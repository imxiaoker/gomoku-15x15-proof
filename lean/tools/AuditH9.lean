import ClassAudit
import Classes.H9

set_option maxHeartbeats 0 in
run_cmd ClassAudit.run (some (6, 7))

#print axioms Classes.H9.checked
#print axioms Classes.H9.bound
