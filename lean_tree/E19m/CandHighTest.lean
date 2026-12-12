import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace CandHighTest
#eval (lookupCand 7936, candAt (lookupCand 7936))
#eval (lookupCand 4096, candAt (lookupCand 4096), popc 4096)
theorem hi7936 : candAt (lookupCand 7936) = 7936 := by decide +kernel
#print axioms hi7936
end CandHighTest
