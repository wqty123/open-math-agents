import E19m.LowcliqueLegalCompute
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2 E19LowcliqueLegalCompute
namespace LegalCBench

def row : List Nat := [7,25,42,52,76,449,578]

def scanLegalC (row : List Nat) (cost : Nat) : List Nat := legalIndicesC row cost

set_option maxHeartbeats 20000000 in
theorem legalc_len : (scanLegalC row 17).length = 211 := by
  decide +kernel

#print axioms legalc_len
end LegalCBench
