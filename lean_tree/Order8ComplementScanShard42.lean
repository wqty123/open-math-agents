import Order8ComplementScanLightCommon

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8ComplementScanLight

def complementScanShard42 : CNode :=
(CNode.branch 22 (CNode.branch 23 (CNode.branch 25 (CNode.branch 3 (CNode.branch 4 (CNode.branch 5 (CNode.independent 119) (CNode.branch 8 (CNode.branch 18 (CNode.branch 19 (CNode.branch 13 (CNode.branch 20 (CNode.independent 126) (CNode.cover 2 16 32 73 132)) (CNode.branch 20 (CNode.branch 24 (CNode.branch 26 (CNode.branch 27 (CNode.branch 6 (CNode.branch 21 (CNode.independent 250) CNode.invalid) CNode.invalid) (CNode.branch 6 (CNode.branch 21 (CNode.canonical 880153168) CNode.invalid) CNode.invalid)) (CNode.cover 2 12 16 65 160)) (CNode.cover 2 12 32 65 144)) CNode.invalid)) (CNode.cover 2 16 40 65 132)) (CNode.cover 2 24 32 65 132)) (CNode.cover 10 16 32 65 132))) (CNode.branch 5 (CNode.branch 8 (CNode.branch 18 (CNode.branch 20 (CNode.branch 13 (CNode.branch 19 (CNode.independent 126) (CNode.cover 2 16 41 64 132)) (CNode.branch 19 (CNode.branch 24 (CNode.branch 27 (CNode.branch 26 (CNode.branch 6 (CNode.branch 21 (CNode.independent 250) CNode.invalid) CNode.invalid) (CNode.branch 6 (CNode.branch 21 (CNode.canonical 927339088) CNode.invalid) CNode.invalid)) (CNode.cover 2 12 16 33 192)) (CNode.cover 2 12 33 64 144)) CNode.invalid)) (CNode.cover 2 16 33 72 132)) (CNode.cover 2 24 33 64 132)) (CNode.cover 10 16 33 64 132)) CNode.invalid)) (CNode.branch 8 (CNode.branch 19 (CNode.branch 20 (CNode.branch 26 (CNode.branch 27 (CNode.branch 24 (CNode.branch 4 (CNode.branch 5 (CNode.branch 6 (CNode.branch 13 (CNode.branch 18 (CNode.independent 126) (CNode.cover 2 25 32 64 132)) (CNode.branch 18 (CNode.branch 21 (CNode.independent 250) CNode.invalid) CNode.invalid)) CNode.invalid) CNode.invalid) CNode.invalid) (CNode.branch 4 (CNode.branch 5 (CNode.branch 6 (CNode.branch 13 (CNode.branch 18 (CNode.independent 126) CNode.invalid) (CNode.branch 18 (CNode.branch 21 (CNode.canonical 929305168) CNode.invalid) CNode.invalid)) CNode.invalid) CNode.invalid) CNode.invalid)) (CNode.branch 24 (CNode.branch 4 (CNode.branch 5 (CNode.branch 6 (CNode.branch 13 (CNode.branch 18 (CNode.independent 126) (CNode.cover 2 4 25 32 192)) (CNode.cover 2 12 17 32 192)) CNode.invalid) CNode.invalid) CNode.invalid) CNode.invalid)) (CNode.branch 5 (CNode.branch 4 (CNode.branch 13 (CNode.branch 18 (CNode.independent 126) (CNode.cover 2 4 25 64 160)) (CNode.cover 2 12 17 64 160)) CNode.invalid) CNode.invalid)) (CNode.cover 2 17 32 72 132)) (CNode.cover 2 17 40 64 132)) (CNode.cover 10 17 32 64 132))) (CNode.cover 2 9 16 96 132)) (CNode.cover 2 9 32 80 132)) (CNode.cover 2 9 48 64 132))

/-- Kernel validation of shard 42. -/
theorem complement_scan_shard42_valid :
    validCNode 17 253575 131076 complementScanShard42 = true := by
  decide +kernel

#print axioms complement_scan_shard42_valid

end Order8ComplementScanLight
