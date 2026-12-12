import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace CandTableTest2048
def sizeOK (b:Nat):Bool := decide (3 ≤ popc b) && decide (popc b ≤ 5)
def oneOK (b:Nat):Bool := if sizeOK b then decide (candAt (lookupCand b) = b) else true
def tableOKFrom (start len:Nat) : Bool := ((List.range len).map (·+start)).all oneOK
set_option maxHeartbeats 20000000 in
theorem candtable2048 : tableOKFrom 0 2048 = true := by
  decide +kernel
#print axioms candtable2048
end CandTableTest2048
