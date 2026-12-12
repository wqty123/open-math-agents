import E19m.CertC12T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC12T12

def permInds000 : List Nat := List.range' 0 12

theorem permOKChunk000 : permInds000.all (fun i =>
    E19Atomic.permOK 13 (E19FastSatTarget.permFastAt PERMCHUNKS i)) = true := by
  decide +kernel
#print axioms E19CertC12T12.permOKChunk000

end E19CertC12T12
