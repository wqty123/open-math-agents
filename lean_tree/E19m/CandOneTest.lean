import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace CandOneTest
theorem one7 : candAt (lookupCand 7) = 7 := by decide +kernel
#print axioms one7
theorem sz : (decide (3 ≤ popc 7) && decide (popc 7 ≤ 5)) = true := by decide +kernel
#print axioms sz
end CandOneTest
