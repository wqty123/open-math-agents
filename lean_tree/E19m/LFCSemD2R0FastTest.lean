import E19m.LFCSemD2R0
import E19m.LowcliqueForwardSemanticScanFast

open E19BS E19LowcliqueForwardFast2 E19LowcliqueForwardSemanticScanFast

namespace LFCSemD2R0FastTest

set_option maxHeartbeats 40000000 in
theorem sem_d2_row0_fastscanOK :
    (checkRowCertR LFCSemD2R0.parentTargetsD2 LFCSemD2R0.terminalTargetsD2 7 1 3 LFCSemD2R0.streamRow).1 = true := by
  decide +kernel

#print axioms sem_d2_row0_fastscanOK

end LFCSemD2R0FastTest
