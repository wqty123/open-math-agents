import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace CandTableTest
def sizeOK (b:Nat):Bool := decide (3 ≤ popc b) && decide (popc b ≤ 5)
def oneOK (b:Nat):Bool := if sizeOK b then decide (candAt (lookupCand b) = b) else true
def tableOK : Bool := (List.range 8192).all oneOK
set_option maxHeartbeats 20000000 in
theorem candtable_kernel : tableOK = true := by
  decide +kernel
#print axioms candtable_kernel
end CandTableTest
