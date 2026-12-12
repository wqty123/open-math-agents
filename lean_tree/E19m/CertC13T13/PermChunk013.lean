import E19m.CertC13T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC13T13

def permInds013 : List Nat := List.range' 1664 128

theorem permOKChunk013 : permInds013.all (fun i =>
    E19Atomic.permOK 13 (E19FastSatTarget.permFastAt PERMCHUNKS i)) = true := by
  decide +kernel
#print axioms E19CertC13T13.permOKChunk013

end E19CertC13T13
