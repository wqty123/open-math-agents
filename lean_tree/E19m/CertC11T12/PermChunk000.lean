import E19m.CertC11T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC11T12

def permInds000 : List Nat := List.range' 0 21

theorem permOKChunk000 : permInds000.all (fun i =>
    E19Atomic.permOK 13 (E19FastSatTarget.permFastAt PERMCHUNKS i)) = true := by
  decide +kernel
#print axioms E19CertC11T12.permOKChunk000

end E19CertC11T12
