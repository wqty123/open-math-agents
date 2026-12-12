import ScanInsertionAdapter
import E19m.ValidBlocksBitsReflection
import SizeInterMaskCompute
import MaskValidReflect

/-!
Concrete quickScan completeness adapter for validated rows-stream nodes.
-/

namespace QuickScanMaskCompletenessAdapter

open E19Atomic E19AtomicMask E19Sat
open BiglineFamilyBasic SizeInterScanSemantics
open E19SIScanInsertionBridge ScanInsertionAdapter SizeInterMaskCompute

theorem quickScanMask_complete_of_SIScanInsertionOK
    {bs : List Nat} {x : Finset (Fin 13)}
    (hvalidbits : E19ValidBlocksBitsReflection.validBlocksBits bs = true)
    (hscan : SIScanInsertionOK (bs.toFinset.image (decode 13)) x) :
    quickScanMask bs (encode x, costof (popc (encode x))) = true := by
  have hvf := E19ValidBlocksBitsReflection.validFam_of_validBlocksBits hvalidbits
  have hvalid : ValidBigline (bs.toFinset.image (decode 13)) := by
    refine ⟨hvf.1, hvf.2.1, ?_⟩
    rw [E19BiglineBridge.familyCost_eq_costF _ hvf.1]
    exact hvf.2.2
  have hwf : wfBlocks bs = true := by
    simp only [E19ValidBlocksBitsReflection.validBlocksBits, Bool.and_eq_true] at hvalidbits
    exact hvalidbits.1.1.1
  have hscan0 := scanInsertionOK_of_SIScanInsertionOK hvalid.1 hscan
  exact quickScanMask_true_of_scanInsertionOK hwf hvalid hscan0

#print axioms quickScanMask_complete_of_SIScanInsertionOK

end QuickScanMaskCompletenessAdapter
