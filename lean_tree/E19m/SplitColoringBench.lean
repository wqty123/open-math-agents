import E19m.SplitColoringCompute

open E19SplitColoringCompute

namespace SplitColoringBench

def sampleRow : List Nat := [7, 25, 42, 140, 292, 448, 580, 656, 776, 1072, 3200]
def samplePerm : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
def sampleColors : List Nat := [3, 5, 7, 10, 11, 2, 12, 1, 0, 2, 6, 6, 7, 8, 9, 10, 11, 12, 0, 6, 8, 9, 10, 11, 12, 0, 1, 7, 0, 1, 2, 11, 1, 2, 3, 10, 12, 3, 4, 1, 12, 3, 4, 5, 3, 5, 6, 7, 5, 7, 8, 7, 8, 9, 10, 11]

theorem sample_split : splitColoringRowOK sampleRow samplePerm sampleColors = true := by
  decide +kernel
#print axioms sample_split

end SplitColoringBench
