import E19m.ScanPassEnumeration
open E19ScanPassEnumeration
set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000

theorem root_count : (passingCandidateMasks []).length = 2288 := by
  decide +kernel
theorem parent1_count : (passingCandidateMasks [7]).length = 1707 := by
  decide +kernel
#print axioms root_count
#print axioms parent1_count
