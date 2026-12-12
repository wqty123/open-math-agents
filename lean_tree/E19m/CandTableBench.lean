import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace CandTableBench
set_option maxHeartbeats 20000000 in
theorem candtable_kernel :
    (List.range 8192).all (fun b =>
      !(decide (3 ≤ popc b) && decide (popc b ≤ 5)) ||
        decide (candAt (lookupCand b) = b)) = true := by
  decide +kernel
#print axioms candtable_kernel
end CandTableBench
