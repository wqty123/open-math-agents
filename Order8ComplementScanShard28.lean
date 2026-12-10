import Order8ComplementScanLightCommon

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8ComplementScanLight

def complementScanShard28 : CNode :=
(CNode.branch 13 (CNode.branch 14 (CNode.branch 16 (CNode.branch 18 (CNode.branch 20 (CNode.branch 23 (CNode.branch 5 (CNode.independent 95) (CNode.branch 15 (CNode.branch 17 (CNode.branch 19 (CNode.branch 21 (CNode.branch 22 (CNode.branch 10 (CNode.branch 25 (CNode.independent 126) (CNode.cover 4 8 16 97 130)) (CNode.branch 25 (CNode.branch 24 (CNode.branch 27 (CNode.branch 6 (CNode.branch 26 (CNode.independent 252) CNode.invalid) CNode.invalid) (CNode.branch 6 (CNode.branch 26 (CNode.canonical 873948448) CNode.invalid) CNode.invalid)) (CNode.cover 4 8 34 65 144)) CNode.invalid)) (CNode.cover 4 8 48 65 130)) (CNode.branch 22 (CNode.branch 10 (CNode.branch 25 (CNode.independent 126) (CNode.cover 2 4 16 97 136)) (CNode.cover 4 16 34 65 136)) (CNode.cover 2 4 48 65 136))) (CNode.cover 4 16 40 65 130)) (CNode.branch 19 (CNode.branch 22 (CNode.branch 10 (CNode.branch 25 (CNode.independent 126) (CNode.cover 2 8 16 97 132)) (CNode.cover 8 16 34 65 132)) (CNode.cover 2 8 48 65 132)) (CNode.cover 2 16 40 65 132))) (CNode.cover 8 16 36 65 130))) (CNode.cover 4 8 33 80 130)) (CNode.cover 4 16 33 72 130)) (CNode.cover 4 24 33 64 130)) (CNode.cover 8 16 33 68 130)) (CNode.cover 8 20 33 64 130)) (CNode.cover 12 16 33 64 130))

/-- Kernel validation of shard 28. -/
theorem complement_scan_shard28_valid :
    validCNode 19 7071 4112 complementScanShard28 = true := by
  decide +kernel

#print axioms complement_scan_shard28_valid

end Order8ComplementScanLight
