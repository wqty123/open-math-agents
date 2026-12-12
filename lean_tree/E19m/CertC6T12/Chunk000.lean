import E19m.CertC6T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC6T12

def rows000 : List (List Nat × List (Nat × List Nat)) := [
  ([], [(0, [7]), (0, [8]), (0, [9]), (3, [8]), (3, [9]), (4, [9]), (4, [8]), (1, [7]), (1, [8]), (1, [9]), (5, [8]), (5, [9]), (6, [9]), (6, [8]), (2, [7]), (2, [8]), (2, [9]), (7, [8]), (7, [9]), (8, [9]), (8, [8]), (0, [41]), (1, [41]), (2, [41]), (9, [41]), (10, [41]), (11, [41]), (12, [41]), (13, [41]), (14, [41])]),
  ([7], []),
  ([8], []),
  ([9], []),
  ([41], [])]

theorem sat000 : E19FastSatTarget.satOKTargetFast 12 CORE CAND CANDC PERMCOUNT PERMCHUNKS memC rows000 = true := by
  decide +kernel
#print axioms E19CertC6T12.sat000

end E19CertC6T12
