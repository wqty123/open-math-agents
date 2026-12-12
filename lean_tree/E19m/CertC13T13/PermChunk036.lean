import E19m.CertC13T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19CertC13T13

def permInds036 : List Nat := List.range' 4608 128

theorem permOKChunk036 : permInds036.all (fun i =>
    E19Atomic.permOK 13 (E19FastSatTarget.permFastAt PERMCHUNKS i)) = true := by
  decide +kernel
#print axioms E19CertC13T13.permOKChunk036

end E19CertC13T13
