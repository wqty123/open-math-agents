import SplitCertificateCompute

namespace FastListSplitBench

def sampleRow : List Nat := [7, 25, 42, 140, 292, 448, 580, 656, 776, 1072, 3200]
def sampleColorsB : List Nat := [3, 5, 7, 10, 11, 2, 12, 1, 0, 2, 6, 6, 7, 6, 7, 8, 11, 10, 1, 8, 9, 12, 9, 10, 12, 10, 11, 3, 11, 12, 0, 1, 3, 5, 7, 12, 0, 1, 2, 3, 4, 5, 7, 8, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]

theorem sample_fastlist : SplitCert.splitCertificateFastOK 13 13 sampleRow sampleColorsB = true := by
  decide +kernel
#print axioms sample_fastlist

end FastListSplitBench
