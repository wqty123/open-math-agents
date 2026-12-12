import E19m.CertC7T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC7T12

def rows000 : List (List Nat × List (Nat × List Nat)) := [
  ([], [(0, [7]), (3, [7]), (0, [9]), (0, [10]), (0, [11]), (0, [12]), (3, [11]), (0, [23]), (0, [33]), (3, [33]), (1, [7]), (4, [7]), (1, [9]), (1, [10]), (1, [11]), (1, [12]), (2, [7]), (5, [7]), (2, [9]), (2, [10]), (2, [11]), (2, [12]), (4, [11]), (5, [11]), (1, [23]), (2, [23]), (1, [33]), (2, [33]), (4, [33]), (5, [33])]),
  ([7], []),
  ([9], []),
  ([10], []),
  ([11], []),
  ([12], []),
  ([23], []),
  ([33], [])]

theorem sat000 : E19FastSatTarget.satOKTargetFast 12 CORE CAND CANDC PERMCOUNT PERMCHUNKS memC rows000 = true := by
  decide +kernel
#print axioms E19CertC7T12.sat000

end E19CertC7T12
