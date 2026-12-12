import E19m.CertC10T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC10T12

def rows000 : List (List Nat × List (Nat × List Nat)) := [
  ([], [])]

theorem sat000 : E19FastSatTarget.satOKTargetFast 12 CORE CAND CANDC PERMCOUNT PERMCHUNKS memC rows000 = true := by
  decide +kernel
#print axioms E19CertC10T12.sat000

end E19CertC10T12
