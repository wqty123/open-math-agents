import E19m.LowcliqueLegalBitsetReflection
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2 E19LowcliqueLegalBitsetReflection
namespace LegalRBench
def row : List Nat := [7,25,42,52,76,449,578]
def scanLegalR (row : List Nat) (cost : Nat) : List Nat :=
  (List.range ncand35).filter fun i => (legalBitsetR row cost).testBit i
set_option maxHeartbeats 20000000 in
theorem legalr_len : (scanLegalR row 17).length = 211 := by decide +kernel
#print axioms legalr_len
end LegalRBench
