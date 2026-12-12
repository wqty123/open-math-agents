import L3ScanStreamAllStepAdapter
import QuickScanMaskCompletenessAdapter

/-!
Instantiate the all-branch rows-stream scan-step contract with the concrete executable
`quickScanMask` predicate.  This removes the abstract quickScan completeness parameter.
-/

namespace L3ConcreteScanStreamAdapter

open Finset E19Atomic E19AtomicMask E19Sat
open BiglineFamilyBasic SizeInterMaximality
open E19SIScanInsertionBridge E19ScanStreamAlignedBridge E19ScanStreamAllBranches
open PermutationAction PermutationNoOmission OrbitClosureAdapter
open L3ScanStreamAllStepAdapter QuickScanMaskCompletenessAdapter
open SizeInterMaskCompute

abbrev Fam13 := Finset (Finset (Fin 13))

theorem scanStep_of_scanStreamRowsAll_quickScanMask
    {catalog : List (List Nat)}
    {perms : List Nat}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStreamRowsAll (candCost (candList []))
      perms (memRowsCatalog catalog) quickScanMask nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hparents : ∀ R ∈ catalogFamilies catalog,
      ∃ bs ws, (bs, ws) ∈ nodes ∧ bs.toFinset.image (decode 13) = R) :
    ∀ R x, R ∈ catalogFamilies catalog → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ catalogFamilies catalog) (insert x R) := by
  exact scanStep_of_scanStreamRowsAll hsat hperm
    (fun bs x hvalidbits hscan =>
      quickScanMask_complete_of_SIScanInsertionOK hvalidbits hscan)
    hparents

#print axioms scanStep_of_scanStreamRowsAll_quickScanMask


theorem scanStep_of_scanStreamRowsAll_quickScanMask_on
    {catalog : List (List Nat)}
    {perms : List Nat}
    {nodes : List (List Nat × List Nat)}
    (scanRelevant : Fam13 → Prop)
    (hsat : satOKScanStreamRowsAll (candCost (candList []))
      perms (memRowsCatalog catalog) quickScanMask nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hparents : ∀ R ∈ catalogFamilies catalog, scanRelevant R →
      ∃ bs ws, (bs, ws) ∈ nodes ∧ bs.toFinset.image (decode 13) = R) :
    ∀ R x, R ∈ catalogFamilies catalog → scanRelevant R → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ catalogFamilies catalog) (insert x R) := by
  exact scanStep_of_scanStreamRowsAll_on scanRelevant hsat hperm
    (fun bs x hvalidbits hscan =>
      quickScanMask_complete_of_SIScanInsertionOK hvalidbits hscan)
    hparents

#print axioms scanStep_of_scanStreamRowsAll_quickScanMask_on

end L3ConcreteScanStreamAdapter
