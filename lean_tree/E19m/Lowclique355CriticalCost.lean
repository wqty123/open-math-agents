import E19m.Lowclique355IsomorphismCertificates
import E19m.LowcliqueListEvidence

/-!
# Critical-core cost floor for the 355-row lowclique catalog

The first 241 rows of `lowclique355IsoRows` are exactly the critical rows; the remaining
114 are one-triple extensions.  This ordering is fixed by the normalized certificate export.
-/

open E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardReflection E19LowcliqueListEvidence
open Lowclique355IsomorphismCertificates

namespace Lowclique355CriticalCost

def criticalIsoRows : List (Nat × List Nat × List Nat) :=
  lowclique355IsoRows.take 241

def criticalCostOK : Bool :=
  criticalIsoRows.all fun r => decide (20 ≤ costL r.2.2)

theorem criticalCostOK_true : criticalCostOK = true := by
  decide +kernel

theorem costL_ge20_of_mem_criticalIsoRows {w : Nat} {raw can : List Nat}
    (hmem : (w, raw, can) ∈ criticalIsoRows) :
    20 ≤ costL can := by
  have hall := criticalCostOK_true
  simp only [criticalCostOK, List.all_eq_true, decide_eq_true_eq] at hall
  exact hall (w, raw, can) hmem

def criticalWfOK : Bool :=
  criticalIsoRows.all fun r => wfBlocks r.2.2

theorem criticalWfOK_true : criticalWfOK = true := by
  decide +kernel

theorem wfBlocks_of_mem_criticalIsoRows {w : Nat} {raw can : List Nat}
    (hmem : (w, raw, can) ∈ criticalIsoRows) :
    wfBlocks can = true := by
  have hall := criticalWfOK_true
  simp only [criticalWfOK, List.all_eq_true] at hall
  exact hall (w, raw, can) hmem

/-- Semantic form of the catalog fact needed by one-triple extension arithmetic. -/
theorem costF_stateOfMasks_ge20_of_mem_criticalIsoRows {w : Nat} {raw can : List Nat}
    (hmem : (w, raw, can) ∈ criticalIsoRows) :
    20 ≤ costF (stateOfMasks can) := by
  have hwf := wfBlocks_of_mem_criticalIsoRows hmem
  rw [← costL_stateOfMasks_of_wf hwf]
  exact costL_ge20_of_mem_criticalIsoRows hmem

#print axioms criticalCostOK_true
#print axioms criticalWfOK_true
#print axioms costF_stateOfMasks_ge20_of_mem_criticalIsoRows

end Lowclique355CriticalCost
