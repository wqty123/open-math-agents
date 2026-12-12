import E19m.CertC12T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC12T12

def rows000 : List (List Nat × List (Nat × List Nat)) := [
  ([], [(0, [14]), (0, [15]), (3, [15]), (0, [17]), (0, [18]), (6, [15]), (7, [15]), (0, [29]), (3, [29]), (0, [57]), (1, [14]), (1, [15]), (4, [15]), (1, [17]), (1, [18]), (8, [15]), (9, [15]), (2, [14]), (2, [15]), (5, [15]), (2, [17]), (2, [18]), (10, [15]), (11, [15]), (1, [29]), (2, [29]), (4, [29]), (5, [29]), (1, [57]), (2, [57])]),
  ([14], []),
  ([15], []),
  ([17], []),
  ([18], []),
  ([29], []),
  ([57], [])]

theorem sat000 : E19FastSatTarget.satOKTargetFast 12 CORE CAND CANDC PERMCOUNT PERMCHUNKS memC rows000 = true := by
  decide +kernel
#print axioms E19CertC12T12.sat000

end E19CertC12T12
