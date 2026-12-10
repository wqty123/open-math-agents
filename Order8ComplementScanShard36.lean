import Order8ComplementScanLightCommon

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8ComplementScanLight

def complementScanShard36 : CNode :=
(CNode.branch 13 (CNode.branch 15 (CNode.branch 16 (CNode.branch 19 (CNode.branch 20 (CNode.branch 25 (CNode.branch 4 (CNode.branch 5 (CNode.independent 111) (CNode.branch 14 (CNode.branch 17 (CNode.branch 18 (CNode.branch 21 (CNode.branch 22 (CNode.branch 9 (CNode.branch 23 (CNode.independent 126) (CNode.cover 4 8 32 81 130)) (CNode.branch 23 (CNode.branch 26 (CNode.branch 27 (CNode.branch 6 (CNode.branch 24 (CNode.independent 252) CNode.invalid) CNode.invalid) (CNode.branch 6 (CNode.branch 24 (CNode.canonical 879846688) CNode.invalid) CNode.invalid)) (CNode.cover 4 8 18 65 160)) CNode.invalid)) (CNode.cover 4 8 48 65 130)) (CNode.branch 22 (CNode.branch 9 (CNode.branch 23 (CNode.independent 126) (CNode.cover 2 4 32 81 136)) (CNode.cover 4 18 32 65 136)) (CNode.cover 2 4 48 65 136))) (CNode.cover 4 24 32 65 130)) (CNode.branch 18 (CNode.branch 22 (CNode.branch 9 (CNode.branch 23 (CNode.independent 126) (CNode.cover 2 8 32 81 132)) (CNode.cover 8 18 32 65 132)) (CNode.cover 2 8 48 65 132)) (CNode.cover 2 24 32 65 132))) (CNode.cover 8 20 32 65 130))) (CNode.branch 5 (CNode.branch 14 (CNode.branch 17 (CNode.branch 18 (CNode.branch 21 (CNode.branch 23 (CNode.branch 9 (CNode.branch 22 (CNode.independent 126) (CNode.cover 4 8 49 64 130)) (CNode.branch 22 (CNode.branch 27 (CNode.branch 26 (CNode.branch 6 (CNode.branch 24 (CNode.independent 252) CNode.invalid) CNode.invalid) (CNode.branch 6 (CNode.branch 24 (CNode.canonical 927032608) CNode.invalid) CNode.invalid)) (CNode.cover 4 8 18 33 192)) CNode.invalid)) (CNode.cover 4 8 33 80 130)) (CNode.branch 23 (CNode.branch 9 (CNode.branch 22 (CNode.independent 126) (CNode.cover 2 4 49 64 136)) (CNode.cover 4 18 33 64 136)) (CNode.cover 2 4 33 80 136))) (CNode.cover 4 24 33 64 130)) (CNode.branch 18 (CNode.branch 23 (CNode.branch 9 (CNode.branch 22 (CNode.independent 126) (CNode.cover 2 8 49 64 132)) (CNode.cover 8 18 33 64 132)) (CNode.cover 2 8 33 80 132)) (CNode.cover 2 24 33 64 132))) (CNode.cover 8 20 33 64 130)) CNode.invalid)) (CNode.cover 4 8 17 96 130)) (CNode.cover 4 17 32 72 130)) (CNode.cover 4 17 40 64 130)) (CNode.cover 8 17 32 68 130)) (CNode.cover 8 17 36 64 130)) (CNode.cover 12 17 32 64 130))

/-- Kernel validation of shard 36. -/
theorem complement_scan_shard36_valid :
    validCNode 20 7567 4104 complementScanShard36 = true := by
  decide +kernel

#print axioms complement_scan_shard36_valid

end Order8ComplementScanLight
