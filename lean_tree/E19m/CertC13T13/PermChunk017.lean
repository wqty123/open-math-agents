import E19m.CertC13T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC13T13

def permInds017 : List Nat := List.range' 2176 128

theorem permOKChunk017 : permInds017.all (fun i =>
    E19Atomic.permOK 13 (E19FastSatTarget.permFastAt PERMCHUNKS i)) = true := by
  decide +kernel
#print axioms E19CertC13T13.permOKChunk017

end E19CertC13T13
