import ScanStreamAllBranches
import ScanInsertionAdapter
import OrbitClosureAdapter
import PermutationNoOmission
import BiglineFamilyBasic

/-!
Endpoint scan-step instantiation for the all-insertion unified stream.
-/

namespace L3ScanStreamAllStepAdapter

open Finset E19Atomic E19AtomicMask E19Sat
open BiglineFamilyBasic SizeInterMaximality
open E19SIScanInsertionBridge E19ScanStreamAllBranches E19ScanStreamAlignedBridge
open PermutationAction PermutationNoOmission OrbitClosureAdapter

abbrev Fam13 := Finset (Finset (Fin 13))

theorem validFam_of_validBigline {H : Fam13} (h : ValidBigline H) :
    E19WeightedDegreeDeletion.ValidFam H := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [← E19BiglineBridge.familyCost_eq_costF H h.1]
  exact h.2.2

/-- If every positive-scan insertion, terminal ones included, consumes a catalog witness,
the unified stream directly supplies the full representative scan-step contract. -/
theorem scanStep_of_scanStreamRowsAll
    {catalog : List (List Nat)}
    {perms : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStreamRowsAll (candCost (candList []))
      perms (memRowsCatalog catalog) quickScan nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hquickcomplete : ∀ bs x,
      E19ValidBlocksBitsReflection.validBlocksBits bs = true →
      SIScanInsertionOK (bs.toFinset.image (decode 13)) x →
        quickScan bs (encode x, costof (popc (encode x))) = true)
    (hparents : ∀ R ∈ catalogFamilies catalog,
      ∃ bs ws, (bs, ws) ∈ nodes ∧ bs.toFinset.image (decode 13) = R) :
    ∀ R x, R ∈ catalogFamilies catalog → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ catalogFamilies catalog) (insert x R) := by
  intro R x hR hxnot hvalid hmax
  rcases hparents R hR with ⟨bs, ws, hnode, hbsR⟩
  have hparentValid : ValidBigline R := by
    have herase := validBigline_erase (insert x R) x hvalid
    rw [Finset.erase_insert hxnot] at herase
    exact herase
  have hvalidFamR := validFam_of_validBigline hparentValid
  have hvalidFamIns := validFam_of_validBigline hvalid
  have hscanR : SIScanInsertionOK R x :=
    (scanInsertionOK_iff_fresh_valid_maximal hvalidFamR).mpr ⟨hxnot, hvalidFamIns, hmax⟩
  have hscanBits : SIScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hbsR]
    exact hscanR
  rcases sat_step_scanStreamRowsAll hsat hperm hquickcomplete bs ws hnode x hscanBits with
    ⟨rows', hmem, e, heq⟩
  have hbase : rows'.toFinset.image (decode 13) ∈ catalogFamilies catalog :=
    memRowsCatalog_mem_catalogFamilies hmem
  have heqR : rows'.toFinset.image (decode 13) = img e (insert x R) := by
    simpa [hbsR] using heq
  have hmap : permFamily e (insert x R) = rows'.toFinset.image (decode 13) := by
    rw [permFamily_eq_img]
    exact heqR.symm
  exact certOrbit_of_referenceEdge (fun Q => Q ∈ catalogFamilies catalog) e hbase hmap

#print axioms scanStep_of_scanStreamRowsAll


/-- Bucket/node-selective form of the all-branch scan-step contract.  Only catalog
representatives satisfying `scanRelevant` need to appear as stream nodes.  This is the
production shard shape: root and terminal catalog entries can be present for the memory
oracle without being scan-checker parent nodes. -/
theorem scanStep_of_scanStreamRowsAll_on
    {catalog : List (List Nat)}
    {perms : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List Nat)}
    (scanRelevant : Fam13 → Prop)
    (hsat : satOKScanStreamRowsAll (candCost (candList []))
      perms (memRowsCatalog catalog) quickScan nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hquickcomplete : ∀ bs x,
      E19ValidBlocksBitsReflection.validBlocksBits bs = true →
      SIScanInsertionOK (bs.toFinset.image (decode 13)) x →
        quickScan bs (encode x, costof (popc (encode x))) = true)
    (hparents : ∀ R ∈ catalogFamilies catalog, scanRelevant R →
      ∃ bs ws, (bs, ws) ∈ nodes ∧ bs.toFinset.image (decode 13) = R) :
    ∀ R x, R ∈ catalogFamilies catalog → scanRelevant R → x ∉ R →
      ValidBigline (insert x R) → MaximalSI (insert x R) x →
      CertOrbit (fun Q => Q ∈ catalogFamilies catalog) (insert x R) := by
  intro R x hR hrel hxnot hvalid hmax
  rcases hparents R hR hrel with ⟨bs, ws, hnode, hbsR⟩
  have hparentValid : ValidBigline R := by
    have herase := validBigline_erase (insert x R) x hvalid
    rw [Finset.erase_insert hxnot] at herase
    exact herase
  have hvalidFamR := validFam_of_validBigline hparentValid
  have hvalidFamIns := validFam_of_validBigline hvalid
  have hscanR : SIScanInsertionOK R x :=
    (scanInsertionOK_iff_fresh_valid_maximal hvalidFamR).mpr ⟨hxnot, hvalidFamIns, hmax⟩
  have hscanBits : SIScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hbsR]
    exact hscanR
  rcases sat_step_scanStreamRowsAll hsat hperm hquickcomplete bs ws hnode x hscanBits with
    ⟨rows', hmem, e, heq⟩
  have hbase : rows'.toFinset.image (decode 13) ∈ catalogFamilies catalog :=
    memRowsCatalog_mem_catalogFamilies hmem
  have heqR : rows'.toFinset.image (decode 13) = img e (insert x R) := by
    simpa [hbsR] using heq
  have hmap : permFamily e (insert x R) = rows'.toFinset.image (decode 13) := by
    rw [permFamily_eq_img]
    exact heqR.symm
  exact certOrbit_of_referenceEdge (fun Q => Q ∈ catalogFamilies catalog) e hbase hmap

#print axioms scanStep_of_scanStreamRowsAll_on


end L3ScanStreamAllStepAdapter
