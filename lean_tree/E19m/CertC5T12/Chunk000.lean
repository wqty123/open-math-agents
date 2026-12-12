import E19m.CertC5T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC5T12

def rows000 : List (List Nat × List (Nat × List Nat)) := [
  ([], [(0, [2]), (3, [2]), (0, [4]), (4, [2]), (9, [4]), (1, [2]), (5, [2]), (1, [4]), (6, [2]), (10, [4]), (2, [2]), (7, [2]), (2, [4]), (8, [2]), (11, [4]), (12, [4]), (13, [4]), (14, [4]), (0, [29]), (1, [29]), (2, [29]), (0, [41]), (1, [41]), (2, [41]), (3, [41]), (5, [41]), (7, [41]), (4, [41]), (6, [41]), (8, [41])]),
  ([2], []),
  ([4], []),
  ([29], []),
  ([41], [])]

theorem sat000 : E19FastSatTarget.satOKTargetFast 12 CORE CAND CANDC PERMCOUNT PERMCHUNKS memC rows000 = true := by
  decide +kernel
#print axioms E19CertC5T12.sat000

end E19CertC5T12
