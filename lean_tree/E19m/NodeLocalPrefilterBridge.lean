import E19m.QuickScanMaskReflection
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19NodeLocalPrefilterBridge

/-- The exact node-local legality/cost prefilter is complete for every executable SI scan
pass.  This uses only the fact that `legalBits` is the first component of
`quickScanMask`; no scan candidate is discarded by the prefilter. -/
theorem encode_mem_candList_of_quickScanMask {bs : List ℕ} {x : Finset (Fin 13)}
    (h : E19QuickScanMaskReflection.quickScanMask bs (encode x) = true) :
    encode x ∈ candList bs := by
  have hl : legalBits bs (encode x) = true := by
    unfold E19QuickScanMaskReflection.quickScanMask at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact h.1.1
  exact mem_candList hl

/-- Candidate-cost form of the same prefilter completeness fact. -/
theorem encode_candCost_mem_candCost_of_quickScanMask {bs : List ℕ} {x : Finset (Fin 13)}
    (h : E19QuickScanMaskReflection.quickScanMask bs (encode x) = true) :
    (encode x, costof (popc (encode x))) ∈ candCost (candList bs) := by
  exact List.mem_map.mpr ⟨encode x, encode_mem_candList_of_quickScanMask h, rfl⟩

/-- Semantic form: every semantic SI scan insertion survives the exact node-local
legality/cost prefilter.  Thus `candCost (candList bs)` is a sound local candidate list
for the compressed checker; smaller lists are also sound if they include all these
passing candidates. -/
theorem encode_candCost_mem_candCost_of_scanInsertionOK {bs : List ℕ}
    (hwf : wfBlocks bs = true) {x : Finset (Fin 13)}
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (bs.toFinset.image (decode 13)) x) :
    (encode x, costof (popc (encode x))) ∈ candCost (candList bs) := by
  have hq := (E19QuickScanMaskReflection.quickScanMask_iff_scanInsertionOK hwf x).mpr hscan
  exact encode_candCost_mem_candCost_of_quickScanMask hq

/-- Generic inclusion transfer: any node-local candidate list containing the exact
legality/cost prefilter is complete for semantic scan insertions. -/
theorem mem_local_candidates_of_scanInsertionOK_of_prefilter_subset {bs : List ℕ}
    (hwf : wfBlocks bs = true) {cs : List (ℕ × ℕ)}
    (hsub : ∀ bc ∈ candCost (candList bs), bc ∈ cs)
    {x : Finset (Fin 13)}
    (hscan : E19SIScanInsertionBridge.SIScanInsertionOK
      (bs.toFinset.image (decode 13)) x) :
    (encode x, costof (popc (encode x))) ∈ cs := by
  exact hsub _ (encode_candCost_mem_candCost_of_scanInsertionOK hwf hscan)

#print axioms encode_candCost_mem_candCost_of_scanInsertionOK
#print axioms mem_local_candidates_of_scanInsertionOK_of_prefilter_subset

end E19NodeLocalPrefilterBridge
