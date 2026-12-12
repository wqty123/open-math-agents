import E19m.CertC12T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC12T13

def rows000 : List (List Nat × List (Nat × List Nat)) := [
  ([], [(0, [78])]),
  ([78], [])]

theorem sat000 : E19FastSatTarget.satOKTargetFast 13 CORE CAND CANDC PERMCOUNT PERMCHUNKS memC rows000 = true := by
  decide +kernel
#print axioms E19CertC12T13.sat000

end E19CertC12T13
