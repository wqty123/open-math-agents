import E19m.LowcliqueLegalBitsetReflection
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2 E19LowcliqueLegalBitsetReflection
namespace ProfLegal

def row : List Nat := [7,25,42,52,76,449,578]
theorem x : ((List.range ncand35).filter fun i => (costMask (23-17)).testBit i).length = 211 := by decide +kernel
#print axioms x
end ProfLegal
