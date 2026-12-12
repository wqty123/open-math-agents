import E19m.InternalFactorizationCompute

open E19InternalFactorizationCompute

namespace InternalFactorizationBench

def rrEdgeColors : Nat := 0

def sampleRow : List Nat := [7,56,76,138,193,276,322,776,1041,2305,2576]
def sampleEdgeColors : Nat := 2294569154291498881825944095293329625918217033308532164474485338906620284976464870609101235947056236696473373116825413396587490630310562570213744943898847156795911431542288
def sampleLargeColors : Nat := 11649936536080

theorem sample_internal : internalFactorizationRowOK sampleRow sampleEdgeColors sampleLargeColors = true := by
  decide +kernel
#print axioms sample_internal

end InternalFactorizationBench
