import E19m.CertC3T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC3T12

def rows000 : List (List Nat × List (Nat × List Nat)) := [
  ([], [(0, [18]), (1, [18]), (2, [18]), (3, [18])]),
  ([18], [])]

theorem sat000 : E19FastSatTarget.satOKTargetFast 12 CORE CAND CANDC PERMCOUNT PERMCHUNKS memC rows000 = true := by
  decide +kernel
#print axioms E19CertC3T12.sat000

end E19CertC3T12
