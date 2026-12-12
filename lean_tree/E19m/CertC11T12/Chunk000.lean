import E19m.CertC11T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC11T12

def rows000 : List (List Nat × List (Nat × List Nat)) := [
  ([], [(0, [12]), (0, [13]), (3, [13]), (4, [13]), (5, [13]), (6, [13]), (7, [13]), (0, [19]), (0, [38]), (8, [38]), (1, [12]), (1, [13]), (9, [13]), (10, [13]), (11, [13]), (12, [13]), (13, [13]), (1, [19]), (2, [12]), (2, [13]), (14, [13]), (15, [13]), (16, [13]), (17, [13]), (18, [13]), (2, [19]), (1, [38]), (2, [38]), (19, [38]), (20, [38])]),
  ([12], []),
  ([13], []),
  ([19], []),
  ([38], [])]

theorem sat000 : E19FastSatTarget.satOKTargetFast 12 CORE CAND CANDC PERMCOUNT PERMCHUNKS memC rows000 = true := by
  decide +kernel
#print axioms E19CertC11T12.sat000

end E19CertC11T12
