import ScanStreamAlignedBridge
import ScanInsertionAdapter
import OrbitClosureAdapter
import L3ScanEndpointAdapter

/-!
Instantiate the internal half of the representative scan-step contract from the
SPEC-v2 rows stream.  High-cost terminal children are deliberately not handled here;
they are supplied by `scanStep_of_internal_and_terminalCoverage`.
-/

namespace L3ScanStreamStepAdapter

open Finset E19Atomic E19AtomicMask E19Sat
open BiglineFamilyBasic SizeInterMaximality
open E19SIScanInsertionBridge E19ScanStreamAlignedBridge
open PermutationAction PermutationNoOmission OrbitClosureAdapter

abbrev Fam13 := Finset (Finset (Fin 13))

theorem validFam_of_validBigline {H : Fam13} (h : ValidBigline H) :
    E19WeightedDegreeDeletion.ValidFam H := by
  refine ⟨h.1, h.2.1, ?_⟩
  rw [← E19BiglineBridge.familyCost_eq_costF H h.1]
  exact h.2.2

/-- The internal scan stream supplies the low-cost half of representative scan closure,
provided every semantic base-catalog representative is present as a stream node. -/
theorem internalStep_of_scanStreamRows
    {catalog : List (List Nat)}
    {perms : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStreamRowsWith (candCost (candList []))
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
      familyCost (insert x R) ≤ 21 →
      CertOrbit (fun Q => Q ∈ catalogFamilies catalog) (insert x R) := by
  intro R x hR hxnot hvalid hmax hcostle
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
  have hwf : wfBlocks bs = true := by
    unfold satOKScanStreamRowsWith at hsat
    rw [Bool.and_eq_true] at hsat
    have hn := (List.all_eq_true.mp hsat.2) (bs, ws) hnode
    rw [Bool.and_eq_true] at hn
    simp only [E19ValidBlocksBitsReflection.validBlocksBits, Bool.and_eq_true] at hn
    exact hn.1.1.1.1
  have hpop : popc (encode x) = x.card := by
    rw [← card_decode, decode_encode]
  have hxline : lineCost x = costof x.card :=
    E19BiglineBridge.lineCost_eq_costof_of_size_range x
      (hvalid.1 x (Finset.mem_insert_self x R)).1
      (hvalid.1 x (Finset.mem_insert_self x R)).2
  have hcostEq : familyCost (insert x R) =
      costL bs + costof (popc (encode x)) := by
    have hcl : costL bs = costF R := by
      rw [costL_eq hwf, hbsR]
    have hfamcost : familyCost R = costF R :=
      E19BiglineBridge.familyCost_eq_costF R hparentValid.1
    rw [familyCost_insert R x hxnot, hpop]
    omega
  have hstreamcost : costL bs + costof (popc (encode x)) ≤ 21 := by
    rw [← hcostEq]
    exact hcostle
  rcases sat_step_scanStreamRowsWith hsat hperm hquickcomplete bs ws hnode x hscanBits hstreamcost with
    ⟨rows', hmem, e, heq⟩
  have hbase : rows'.toFinset.image (decode 13) ∈ catalogFamilies catalog :=
    memRowsCatalog_mem_catalogFamilies hmem
  have heqR : rows'.toFinset.image (decode 13) = img e (insert x R) := by
    simpa [hbsR] using heq
  have hmap : permFamily e (insert x R) = rows'.toFinset.image (decode 13) := by
    rw [permFamily_eq_img]
    exact heqR.symm
  exact certOrbit_of_referenceEdge (fun Q => Q ∈ catalogFamilies catalog) e hbase hmap

#print axioms validFam_of_validBigline
#print axioms internalStep_of_scanStreamRows

end L3ScanStreamStepAdapter
