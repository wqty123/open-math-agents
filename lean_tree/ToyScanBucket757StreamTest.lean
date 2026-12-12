import L3ConcreteScanStreamAdapter
import L3EndpointAssembly

namespace ToyScanBucket757StreamTest

open Finset E19Atomic E19AtomicMask E19Sat
open BiglineFamilyBasic SizeInterMaximality
open E19SIScanInsertionBridge E19ScanStreamAllBranches E19ScanStreamAlignedBridge
open PermutationAction PermutationNoOmission OrbitClosureAdapter
open L3ScanStreamAllStepAdapter L3ConcreteScanStreamAdapter QuickScanMaskCompletenessAdapter
open SizeInterMaskCompute

def toyRootRows : List Nat := []
def toyParentRows : List Nat := [7, 56, 73, 82, 145, 394]
def toyChildRows : List Nat := [7, 56, 73, 82, 145, 228, 394]
def toyCatalog : List (List Nat) := [toyRootRows, toyParentRows, toyChildRows]
def toyPerms : List Nat := [0xc5a928398a418820]
def toyNodes : List (List Nat × List Nat) := [(toyParentRows, [0])]

theorem toyPerms_ok : toyPerms.all (permOK 13) = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
theorem toyNodes_sat :
    satOKScanStreamRowsAll (candCost (candList []))
      toyPerms (memRowsCatalog toyCatalog) quickScanMask toyNodes = true := by
  decide +kernel

#print axioms toyNodes_sat

open L3EndpointAssembly

theorem toyParents_bucket757 :
    ∀ R ∈ catalogFamilies toyCatalog, bucketCode R = 757 →
      ∃ bs ws, (bs, ws) ∈ toyNodes ∧ bs.toFinset.image (decode 13) = R := by
  intro R hR hcode
  simp [catalogFamilies, toyCatalog] at hR
  rcases hR with rfl | rfl | rfl
  · simp [bucketCode, toyRootRows] at hcode
  · exact ⟨toyParentRows, [0], by simp [toyNodes], rfl⟩
  · have h985 : bucketCode (toyChildRows.toFinset.image (decode 13)) = 985 := by
      decide +kernel
    rw [h985] at hcode
    omega

theorem toyScanStep_bucket757 :
    ∀ R x, R ∈ catalogFamilies toyCatalog → bucketCode R = 757 → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ catalogFamilies toyCatalog) (insert x R) :=
  scanStep_of_scanStreamRowsAll_quickScanMask_on
    (fun R => bucketCode R = 757) toyNodes_sat toyPerms_ok toyParents_bucket757

#print axioms toyScanStep_bucket757

end ToyScanBucket757StreamTest
