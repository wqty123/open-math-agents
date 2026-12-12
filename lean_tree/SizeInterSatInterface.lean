import E19m.Sat
import SizeInterScanSemantics
import PermutationNoOmission
import E19BiglineBridge
import MaskValidReflect
import SizeInterMaskCompute
import SizeInterCertificateComputeCore
import CompletableBigline

/-!
Certificate-checker interface for the size/intersection scan.

This file isolates the exact remaining finite obligation in the same style as
`E19Sat.sat_step`, but without trusting any particular scalar scan implementation.
The executable predicate `quickScan` is parameterized; the bitplane development is
responsible for proving its completeness against `ScanInsertionOK`.
-/

open Finset E19Atomic E19AtomicMask E19Sat
open SizeInterScanSemantics SizeInterMaximality BiglineFamilyBasic MaskValidReflect SizeInterMaskCompute

namespace SizeInterSat

theorem checkNodeScan_sound {candL perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (ws : List (Nat × List Nat)),
      checkNodeScan candL perms mem bs quickScan cs ws = true →
      ∀ bc ∈ cs, quickScan bs bc = true →
        ∃ w, attemptOK [] candL perms mem bs bc.1 w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hq
    unfold checkNodeScan at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hq] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc : quickScan bs c = true
      · rw [if_pos hc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hq
      · rw [if_neg hc] at h
        exact ih ws h b hb' hq


/-- Every size-3/4/5 line mask occurs in the root candidate catalog. -/
theorem encode_mem_candList_nil (x : Finset (Fin 13))
    (hsize : 3 ≤ x.card ∧ x.card ≤ 5) :
    encode x ∈ candList [] := by
  have hp : popc (encode x) = x.card := by
    rw [← card_decode, decode_encode]
  have hcost : costof x.card ≤ 23 := by
    unfold costof
    split_ifs <;> omega
  have hlegal : Legal (∅ : Finset (Finset (Fin 13))) x := by
    refine ⟨hsize.1, hsize.2, ?_, ?_⟩
    · intro U hU
      contradiction
    · simp [costF]
      exact hcost
  exact mem_candList (legalBits_of_legal (bs := []) rfl hlegal)

theorem encode_candCost_mem_candList_nil (x : Finset (Fin 13))
    (hsize : 3 ≤ x.card ∧ x.card ≤ 5) :
    (encode x, costof (popc (encode x))) ∈ candCost (candList []) := by
  exact List.mem_map.mpr ⟨encode x, encode_mem_candList_nil x hsize, rfl⟩

#print axioms encode_candCost_mem_candList_nil

/-- Scan-certificate completeness step.

If the checker certificate is valid and `quickScan` is complete for semantic
`ScanInsertionOK`, then every semantic insertion into a represented state has a
represented child in the explicit-permutation orbit.  This is exactly the local step
needed by `PermutationNoOmission`, modulo catalog membership of the encoded candidate. -/
theorem scan_sat_step {candL perms : List Nat} {candC : List (Nat × Nat)} {mem : List Nat → Bool}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List (Nat × List Nat))}
    (hsat : satOKScan candL candC perms mem quickScan nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes)
    (hquickcomplete : ∀ bs x,
      ScanInsertionOK (bs.toFinset.image (decode 13)) x →
        quickScan bs (encode x, costof (popc (encode x))) = true)
    (t : List Nat) (ht : mem t = true)
    (W : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hW : stateOf [] candL t = W)
    (hscan : ScanInsertionOK W x)
    (hcandin : (encode x, costof (popc (encode x))) ∈ candC) :
    ∃ t', mem t' = true ∧ ∃ g : Fin 13 ≃ Fin 13,
      stateOf [] candL t' = img g (insert x W) := by
  classical
  obtain ⟨ws, hws⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hwf, hchk⟩ := hnode
  set bs := blocksOf [] candL t with hbs
  have hbseq : bs.toFinset.image (decode 13) = W := by
    simpa [bs, stateOf] using hW
  have hscanbs : ScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hbseq]
    exact hscan
  have hq := hquickcomplete bs x hscanbs
  obtain ⟨⟨pid, t'⟩, hatt⟩ :=
    checkNodeScan_sound candC ws hchk _ hcandin hq
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by decide : 0 < 13) hp with hg
  refine ⟨t', hm', g, ?_⟩
  have h1 : stateOf [] candL t' =
      (((encode x) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel]
  rw [h1, List.toFinset_cons, image_insert, decode_encode]
  rw [hbseq]

#print axioms scan_sat_step

/-- Exact states represented by a catalog membership oracle. -/
def CatalogCertified (candL : List Nat) (mem : List Nat → Bool)
    (H : Finset (Finset (Fin 13))) : Prop :=
  ∃ t, mem t = true ∧ stateOf [] candL t = H

/-- The scan checker certificate supplies exactly the `hcover` obligation required by
`SizeInterCoverageInterface`, when instantiated with the root catalog of all size-3/4/5
line masks.  The remaining mathematical/computational obligations are therefore only:

* the catalog contains the empty root state;
* every catalog state is a valid big-line family;
* the executable `quickScan` is complete for semantic `ScanInsertionOK`.

No canonicalization correctness or trusted lookup is used: every child edge is rechecked
through `attemptOK` with an explicit 5-bit permutation witness. -/
theorem scanInsertionCoverage_of_satOK_rootCatalog
    {perms : List Nat} {mem : List Nat → Bool}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List (Nat × List Nat))}
    (hsat : satOKScan (candList []) (candCost (candList [])) perms mem quickScan nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes)
    (hquickcomplete : ∀ bs x,
      ScanInsertionOK (bs.toFinset.image (decode 13)) x →
        quickScan bs (encode x, costof (popc (encode x))) = true) :
    ∀ R x, CatalogCertified (candList []) mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit (CatalogCertified (candList []) mem) (insert x R) := by
  intro R x hcert hscan
  rcases hcert with ⟨t, ht, hW⟩
  have hcandin := encode_candCost_mem_candList_nil x hscan.sizeOk
  obtain ⟨t', ht', g, hg⟩ :=
    scan_sat_step hsat hperm hmem hquickcomplete t ht R x hW hscan hcandin
  have hrep : CatalogCertified (candList []) mem (stateOf [] (candList []) t') :=
    ⟨t', ht', rfl⟩
  have hmap : PermutationAction.permFamily g (insert x R) = stateOf [] (candList []) t' := by
    rw [E19BiglineBridge.permFamily_eq_img, ← hg]
  exact PermutationNoOmission.certOrbit_of_referenceEdge
    (CatalogCertified (candList []) mem) g hrep hmap

#print axioms scanInsertionCoverage_of_satOK_rootCatalog

/-- Specification-first executable scan predicate.  It is the exact Boolean form of
`ScanInsertionOK`; finite quantifiers are kernel-decidable because lines are finite sets.
This removes all remaining semantic reflection gaps.  Generated artifacts may later use
bitplane/constant-DAG computation, but their correctness target is fixed exactly. -/
def quickScanSemantic (bs : List Nat) (bc : Nat × Nat) : Bool :=
  let F := bs.toFinset.image (decode 13)
  let x := decode 13 bc.1
  decide (x ∉ F) &&
  decide (3 ≤ x.card ∧ x.card ≤ 5) &&
  decide (∀ m ∈ F, (x ∩ m).card ≤ 1) &&
  decide (lineCost x + familyCost F ≤ 23) &&
  decide (∀ m ∈ F, m.card ≤ x.card) &&
  decide (∀ m ∈ F, m.card = x.card →
    interCount F x ≥ interCount F m + (if Intersects m x then 1 else 0))

theorem quickScanSemantic_complete (bs : List Nat) (x : Finset (Fin 13))
    (hscan : ScanInsertionOK (bs.toFinset.image (decode 13)) x) :
    quickScanSemantic bs (encode x, costof (popc (encode x))) = true := by
  unfold quickScanSemantic
  rw [decode_encode]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hscan.notMem, hscan.sizeOk⟩, hscan.pairLegal⟩, hscan.costOk⟩,
    hscan.sizeMax⟩, hscan.tiedPass⟩

/-- Concrete certificate interface using the exact semantic scan predicate.  A true
`hsat` kernel evaluation is now sufficient for the scan-coverage obligation; there is
no separate quick-scan reflection assumption. -/
theorem scanInsertionCoverage_of_semanticSatOK_rootCatalog
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × List Nat))}
    (hsat : satOKScan (candList []) (candCost (candList [])) perms mem quickScanSemantic nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes) :
    ∀ R x, CatalogCertified (candList []) mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit (CatalogCertified (candList []) mem) (insert x R) := by
  exact scanInsertionCoverage_of_satOK_rootCatalog hsat hperm hmem
    (fun bs x hscan => quickScanSemantic_complete bs x hscan)

#print axioms quickScanSemantic_complete
#print axioms scanInsertionCoverage_of_semanticSatOK_rootCatalog


/-! ### Local candidate-list certificate format

The fixed global catalog format is simple but iterates all 2288 root candidates at every
state.  DVFEC can instead store/check only the cost/legality-prefiltered candidates of
that node.  The following local format makes the remaining filter-completeness obligation
explicit without baking any particular filter implementation into the interface. -/

theorem checkNodeScanLocal_sound {candL perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (ws : List (Nat × List Nat)),
      checkNodeScanLocal candL perms mem bs quickScan cs ws = true →
      ∀ bc ∈ cs, quickScan bs bc = true →
        ∃ w, attemptOK [] candL perms mem bs bc.1 w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hq
    unfold checkNodeScanLocal at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hq] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc : quickScan bs c = true
      · rw [if_pos hc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hq
      · rw [if_neg hc] at h
        exact ih ws h b hb' hq

/-- Completeness step for node-local filtered candidate lists.  `hcandcomplete` is the
only filter obligation: every semantic scan insertion must appear in that node's local
candidate list.  Cheap legality/cost prefiltering is safe precisely because semantic
`ScanInsertionOK` implies those conditions. -/
theorem scan_sat_step_local {candL perms : List Nat} {mem : List Nat → Bool}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List (Nat × Nat) × List (Nat × List Nat))}
    (hsat : satOKScanLocal candL perms mem quickScan nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true →
      ∃ cs ws, (t, cs, ws) ∈ nodes)
    (hquickcomplete : ∀ bs x,
      wfBlocks bs = true →
      ValidBigline (bs.toFinset.image (decode 13)) →
      ScanInsertionOK (bs.toFinset.image (decode 13)) x →
        quickScan bs (encode x, costof (popc (encode x))) = true)
    (hcandcomplete : ∀ t cs ws x,
      (t, cs, ws) ∈ nodes →
      ScanInsertionOK ((blocksOf [] candL t).toFinset.image (decode 13)) x →
        (encode x, costof (popc (encode x))) ∈ cs)
    (t : List Nat) (ht : mem t = true)
    (W : Finset (Finset (Fin 13))) (x : Finset (Fin 13))
    (hW : stateOf [] candL t = W)
    (hscan : ScanInsertionOK W x) :
    ∃ t', mem t' = true ∧ ∃ g : Fin 13 ≃ Fin 13,
      stateOf [] candL t' = img g (insert x W) := by
  classical
  obtain ⟨cs, ws, hws⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hvalidbits, hchk⟩ := hnode
  set bs := blocksOf [] candL t with hbs
  have hbseq : bs.toFinset.image (decode 13) = W := by
    simpa [bs, stateOf] using hW
  have hscanbs : ScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hbseq]
    exact hscan
  have hvalidbs : ValidBigline (bs.toFinset.image (decode 13)) :=
    validBigline_of_validBlocksBits hvalidbits
  have hwf : wfBlocks bs = true := wfBlocks_of_validBlocksBits hvalidbits
  have hq := hquickcomplete bs x hwf hvalidbs hscanbs
  have hcandin : (encode x, costof (popc (encode x))) ∈ cs := by
    exact hcandcomplete t cs ws x hws (by simpa [hbs] using hscanbs)
  obtain ⟨⟨pid, t'⟩, hatt⟩ :=
    checkNodeScanLocal_sound cs ws hchk _ hcandin hq
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by decide : 0 < 13) hp with hg
  refine ⟨t', hm', g, ?_⟩
  have h1 : stateOf [] candL t' =
      (((encode x) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel]
  rw [h1, List.toFinset_cons, image_insert, decode_encode]
  rw [hbseq]

/-- Local-list version of the exact `hcover` adapter. -/
theorem scanInsertionCoverage_of_satOKLocal_rootCatalog
    {perms : List Nat} {mem : List Nat → Bool}
    {quickScan : List Nat → (Nat × Nat) → Bool}
    {nodes : List (List Nat × List (Nat × Nat) × List (Nat × List Nat))}
    (hsat : satOKScanLocal (candList []) perms mem quickScan nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ cs ws, (t, cs, ws) ∈ nodes)
    (hquickcomplete : ∀ bs x,
      wfBlocks bs = true →
      ValidBigline (bs.toFinset.image (decode 13)) →
      ScanInsertionOK (bs.toFinset.image (decode 13)) x →
        quickScan bs (encode x, costof (popc (encode x))) = true)
    (hcandcomplete : ∀ t cs ws x,
      (t, cs, ws) ∈ nodes →
      ScanInsertionOK ((blocksOf [] (candList []) t).toFinset.image (decode 13)) x →
        (encode x, costof (popc (encode x))) ∈ cs) :
    ∀ R x, CatalogCertified (candList []) mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit (CatalogCertified (candList []) mem) (insert x R) := by
  intro R x hcert hscan
  rcases hcert with ⟨t, ht, hW⟩
  obtain ⟨t', ht', g, hg⟩ :=
    scan_sat_step_local hsat hperm hmem hquickcomplete hcandcomplete t ht R x hW hscan
  have hrep : CatalogCertified (candList []) mem (stateOf [] (candList []) t') :=
    ⟨t', ht', rfl⟩
  have hmap : PermutationAction.permFamily g (insert x R) = stateOf [] (candList []) t' := by
    rw [E19BiglineBridge.permFamily_eq_img, ← hg]
  exact PermutationNoOmission.certOrbit_of_referenceEdge
    (CatalogCertified (candList []) mem) g hrep hmap

#print axioms scanInsertionCoverage_of_satOKLocal_rootCatalog


/-- Fully concrete mask-scan certificate adapter.  Unlike the parameterized version,
this leaves no scan-reflection or catalog-validity obligation: node validation includes
`validBlocksBits`, and scan completeness is the proved `quickScanMask` theorem. -/
theorem scanInsertionCoverage_of_maskSatOKLocal_rootCatalog
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × Nat) × List (Nat × List Nat))}
    (hsat : satOKScanLocal (candList []) perms mem quickScanMask nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ cs ws, (t, cs, ws) ∈ nodes)
    (hcandcomplete : ∀ t cs ws x,
      (t, cs, ws) ∈ nodes →
      ScanInsertionOK ((blocksOf [] (candList []) t).toFinset.image (decode 13)) x →
        (encode x, costof (popc (encode x))) ∈ cs) :
    ∀ R x, CatalogCertified (candList []) mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit (CatalogCertified (candList []) mem) (insert x R) := by
  exact scanInsertionCoverage_of_satOKLocal_rootCatalog hsat hperm hmem
    (fun bs x hwf hvalid hscan =>
      SizeInterMaskCompute.quickScanMask_true_of_scanInsertionOK hwf hvalid hscan)
    hcandcomplete

#print axioms scanInsertionCoverage_of_maskSatOKLocal_rootCatalog


/-! ### Specification-complete computed-candidate format

This format computes each node's scan-passing candidate list inside the kernel.  It is
more expensive than a prefiltered certificate, but it has no separate candidate-list
completeness assumption at all.  It is therefore the clean correctness specification
against which optimized prefiltered/bitplane formats can be validated. -/

/-- Computed-candidate certificate: the only remaining enumeration obligations are the
root/membership representation and truth of the kernel checker. -/
theorem scanInsertionCoverage_of_maskSatOKComputed_rootCatalog
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × List Nat))}
    (hsat : satOKScanComputed (candList []) (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ ws, (t, ws) ∈ nodes) :
    ∀ R x, CatalogCertified (candList []) mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit (CatalogCertified (candList []) mem) (insert x R) := by
  intro R x hcert hscan
  rcases hcert with ⟨t, ht, hW⟩
  obtain ⟨ws, hws⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hvalidbits, hchk⟩ := hnode
  set bs := blocksOf [] (candList []) t with hbs
  have hbseq : bs.toFinset.image (decode 13) = R := by
    simpa [bs, stateOf] using hW
  have hscanbs : ScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hbseq]
    exact hscan
  have hvalidbs : ValidBigline (bs.toFinset.image (decode 13)) :=
    validBigline_of_validBlocksBits hvalidbits
  have hwf : wfBlocks bs = true := wfBlocks_of_validBlocksBits hvalidbits
  have hq := SizeInterMaskCompute.quickScanMask_true_of_scanInsertionOK hwf hvalidbs hscanbs
  have hcandroot := encode_candCost_mem_candList_nil x hscan.sizeOk
  have hcandin : (encode x, costof (popc (encode x))) ∈
      scanPassingCandidates (candCost (candList [])) bs := by
    exact List.mem_filter.mpr ⟨hcandroot, hq⟩
  obtain ⟨⟨pid, t'⟩, hatt⟩ :=
    checkNodeScanLocal_sound _ ws hchk _ hcandin hq
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by decide : 0 < 13) hp with hg
  have h1 : stateOf [] (candList []) t' =
      (((encode x) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel]
  have hgimg : stateOf [] (candList []) t' = img g (insert x R) := by
    rw [h1, List.toFinset_cons, image_insert, decode_encode]
    rw [hbseq]
  have hrep : CatalogCertified (candList []) mem (stateOf [] (candList []) t') :=
    ⟨t', hm', rfl⟩
  have hmap : PermutationAction.permFamily g (insert x R) = stateOf [] (candList []) t' := by
    rw [E19BiglineBridge.permFamily_eq_img, ← hgimg]
  exact PermutationNoOmission.certOrbit_of_referenceEdge
    (CatalogCertified (candList []) mem) g hrep hmap

#print axioms scanInsertionCoverage_of_maskSatOKComputed_rootCatalog


/-- The exact quick scan splits definitionally into cheap legality and expensive
size/intersection pass arithmetic. -/
theorem quickScanMask_eq_legal_and_pass (bs : List Nat) (bc : Nat × Nat) :
    quickScanMask bs bc =
      (legalBasicScanMask bs bc && passOnlyScanMask bs bc) := rfl

/-- Correctness specification for the scalar legal-oracle format.  The certificate may
store each node's legal candidates as a hint, but the kernel independently recomputes
and equality-checks that list, so no candidate-completeness assumption remains. -/
theorem scanInsertionCoverage_of_satOKScanLegalComputed_rootCatalog
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × Nat) × List (Nat × List Nat))}
    (hsat : satOKScanLegalComputed (candList []) (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ t, mem t = true → ∃ cs ws, (t, cs, ws) ∈ nodes) :
    ∀ R x, CatalogCertified (candList []) mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit (CatalogCertified (candList []) mem) (insert x R) := by
  intro R x hcert hscan
  rcases hcert with ⟨t, ht, hW⟩
  obtain ⟨cs, ws, hws⟩ := hmem t ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnode
  obtain ⟨⟨hvalidbits, hcs⟩, hchk⟩ := hnode
  set bs := blocksOf [] (candList []) t with hbs
  have hbseq : bs.toFinset.image (decode 13) = R := by
    simpa [bs, stateOf] using hW
  have hscanbs : ScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hbseq]
    exact hscan
  have hvalidbs : ValidBigline (bs.toFinset.image (decode 13)) :=
    validBigline_of_validBlocksBits hvalidbits
  have hwf : wfBlocks bs = true := wfBlocks_of_validBlocksBits hvalidbits
  have hq := SizeInterMaskCompute.quickScanMask_true_of_scanInsertionOK hwf hvalidbs hscanbs
  have hqsplit : legalBasicScanMask bs (encode x, costof (popc (encode x))) = true ∧
      passOnlyScanMask bs (encode x, costof (popc (encode x))) = true := by
    rw [← Bool.and_eq_true, ← quickScanMask_eq_legal_and_pass]
    exact hq
  have hcandroot := encode_candCost_mem_candList_nil x hscan.sizeOk
  have hlegalin : (encode x, costof (popc (encode x))) ∈
      legalScanCandidates (candCost (candList [])) bs := by
    exact List.mem_filter.mpr ⟨hcandroot, hqsplit.1⟩
  have hcandin0 : (encode x, costof (popc (encode x))) ∈
      passScanningCandidates (legalScanCandidates (candCost (candList [])) bs) bs := by
    exact List.mem_filter.mpr ⟨hlegalin, hqsplit.2⟩
  have hcandin : (encode x, costof (popc (encode x))) ∈
      passScanningCandidates cs bs := by
    rw [hcs]
    exact hcandin0
  obtain ⟨⟨pid, t'⟩, hatt⟩ :=
    checkNodeScanLocal_sound _ ws hchk _ hcandin hqsplit.2
  simp only [attemptOK, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by decide : 0 < 13) hp with hg
  have h1 : stateOf [] (candList []) t' =
      (((encode x) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    unfold stateOf
    rw [← setEqB_toFinset hse, image_relabel]
  have hgimg : stateOf [] (candList []) t' = img g (insert x R) := by
    rw [h1, List.toFinset_cons, image_insert, decode_encode]
    rw [hbseq]
  have hrep : CatalogCertified (candList []) mem (stateOf [] (candList []) t') :=
    ⟨t', hm', rfl⟩
  have hmap : PermutationAction.permFamily g (insert x R) = stateOf [] (candList []) t' := by
    rw [E19BiglineBridge.permFamily_eq_img, ← hgimg]
  exact PermutationNoOmission.certOrbit_of_referenceEdge
    (CatalogCertified (candList []) mem) g hrep hmap

#print axioms scanInsertionCoverage_of_satOKScanLegalComputed_rootCatalog


/-- Catalog membership in the mask-direct representation. -/
def CatalogCertifiedMasks (mem : List Nat → Bool) (R : Finset (Finset (Fin 13))) : Prop :=
  ∃ bs, mem bs = true ∧ bs.toFinset.image (decode 13) = R

/-- Internal catalog ∪ terminal-row oracle.  `mem` is the internal-state catalog;
`term` is any local oracle for raw terminal children — production uses
`terminalRowOK`, which is purely local (valid masks + cost ≥ 22) and needs no
stream membership. -/
def MaskCertifiedUnion (mem term : List Nat → Bool)
    (R : Finset (Finset (Fin 13))) : Prop :=
  CatalogCertifiedMasks mem R ∨ CatalogCertifiedMasks term R

theorem checkNodeScanMasks_sound {perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (ws : List (Nat × List Nat)),
      checkNodeScanMasks perms mem bs quickScan cs ws = true →
      ∀ bc ∈ cs, quickScan bs bc = true →
        ∃ w, attemptOKMasks perms mem bs bc.1 w = true := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb; simp at hb
  | cons c cs ih =>
    intro ws h b hb hq
    unfold checkNodeScanMasks at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hq] at h
      cases ws with
      | nil => exact absurd h (by simp)
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        exact ⟨w, h.1⟩
    · by_cases hc : quickScan bs c = true
      · rw [if_pos hc] at h
        cases ws with
        | nil => exact absurd h (by simp)
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ih ws' h.2 b hb' hq
      · rw [if_neg hc] at h
        exact ih ws h b hb' hq

/-- Correctness specification for the mask-direct scalar legal-oracle format. -/
theorem scanInsertionCoverage_of_satOKScanLegalMasksComputed_rootCatalog
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × Nat) × List (Nat × List Nat))}
    (hsat : satOKScanLegalMasksComputed (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ bs, mem bs = true → ∃ cs ws, (bs, cs, ws) ∈ nodes) :
    ∀ R x, CatalogCertifiedMasks mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit (CatalogCertifiedMasks mem) (insert x R) := by
  intro R x hcert hscan
  rcases hcert with ⟨bs, ht, hW⟩
  obtain ⟨cs, ws, hws⟩ := hmem bs ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hnode
  obtain ⟨⟨hvalidbits, hcs⟩, hchk⟩ := hnode
  have hscanbs : ScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hW]
    exact hscan
  have hvalidbs : ValidBigline (bs.toFinset.image (decode 13)) :=
    validBigline_of_validBlocksBits hvalidbits
  have hwf : wfBlocks bs = true := wfBlocks_of_validBlocksBits hvalidbits
  have hq := SizeInterMaskCompute.quickScanMask_true_of_scanInsertionOK hwf hvalidbs hscanbs
  have hqsplit : legalBasicScanMask bs (encode x, costof (popc (encode x))) = true ∧
      passOnlyScanMask bs (encode x, costof (popc (encode x))) = true := by
    rw [← Bool.and_eq_true, ← quickScanMask_eq_legal_and_pass]
    exact hq
  have hcandroot := encode_candCost_mem_candList_nil x hscan.sizeOk
  have hlegalin : (encode x, costof (popc (encode x))) ∈
      legalScanCandidates (candCost (candList [])) bs := by
    exact List.mem_filter.mpr ⟨hcandroot, hqsplit.1⟩
  have hcandin0 : (encode x, costof (popc (encode x))) ∈
      passScanningCandidates (legalScanCandidates (candCost (candList [])) bs) bs := by
    exact List.mem_filter.mpr ⟨hlegalin, hqsplit.2⟩
  have hcandin : (encode x, costof (popc (encode x))) ∈
      passScanningCandidates cs bs := by
    rw [hcs]
    exact hcandin0
  obtain ⟨⟨pid, child⟩, hatt⟩ :=
    checkNodeScanMasks_sound _ ws hchk _ hcandin hqsplit.2
  simp only [attemptOKMasks, Bool.and_eq_true, decide_eq_true_eq] at hatt
  obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
  have hp : permOK 13 (perms.getD pid 0) = true := by
    rw [List.getD_eq_getElem _ _ hpid]
    exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
  set g := posEquiv (by decide : 0 < 13) hp with hg
  have h1 : child.toFinset.image (decode 13) =
      (((encode x) :: bs).toFinset.image (decode 13)).image
        (Finset.map g.toEmbedding) := by
    rw [← setEqB_toFinset hse, image_relabel]
  have hgimg : child.toFinset.image (decode 13) = img g (insert x R) := by
    rw [h1, List.toFinset_cons, image_insert, decode_encode]
    rw [hW]
  have hrep : CatalogCertifiedMasks mem (child.toFinset.image (decode 13)) :=
    ⟨child, hm', rfl⟩
  have hmap : PermutationAction.permFamily g (insert x R) = child.toFinset.image (decode 13) := by
    rw [E19BiglineBridge.permFamily_eq_img, ← hgimg]
  exact PermutationNoOmission.certOrbit_of_referenceEdge
    (CatalogCertifiedMasks mem) g hrep hmap

#print axioms scanInsertionCoverage_of_satOKScanLegalMasksComputed_rootCatalog

/-- Stream-checker soundness: every passing candidate yields either a validated
internal witness (child cost ≤ 21) or a locally verified terminal row. -/
theorem checkNodeScanStream_sound {perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (ws : List (Nat × List Nat)),
      checkNodeScanStream perms mem bs quickScan cs ws = true →
      ∀ bc ∈ cs, quickScan bs bc = true →
        (costL bs + bc.2 ≤ 21 → ∃ w, attemptOKMasks perms mem bs bc.1 w = true) ∧
        (22 ≤ costL bs + bc.2 → terminalRowOK (bc.1 :: bs) = true) := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb _; simp at hb
  | cons c cs ih =>
    intro ws h b hb hq
    unfold checkNodeScanStream at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hq] at h
      by_cases hle : costL bs + b.2 ≤ 21
      · rw [if_pos hle] at h
        cases ws with
        | nil => simp at h
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ⟨fun _ => ⟨w, h.1⟩, fun hge => absurd hge (by omega)⟩
      · rw [if_neg hle] at h
        simp only [Bool.and_eq_true] at h
        exact ⟨fun hle' => absurd hle' hle, fun _ => h.1⟩
    · by_cases hc : quickScan bs c = true
      · rw [if_pos hc] at h
        by_cases hle : costL bs + c.2 ≤ 21
        · rw [if_pos hle] at h
          cases ws with
          | nil => simp at h
          | cons w ws' =>
            simp only [Bool.and_eq_true] at h
            exact ih ws' h.2 b hb' hq
        · rw [if_neg hle] at h
          simp only [Bool.and_eq_true] at h
          exact ih ws h.2 b hb' hq
      · rw [if_neg hc] at h
        exact ih ws h b hb' hq

/-- Stream-format scan coverage over the union catalog.  Internal scan-passing
candidates consume ordered `(permIndex, childRows)` witnesses checked against the
internal catalog; terminal candidates (child cost ≥ 22) are derived as `b :: bs`
and certified by the purely local `terminalRowOK` oracle — no stored witness,
no stream membership. -/
theorem scanInsertionCoverage_of_satOKScanStream_union
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × List Nat))}
    (hsat : satOKScanStream (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes) :
    ∀ R x, CatalogCertifiedMasks mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit
        (MaskCertifiedUnion mem terminalRowOK) (insert x R) := by
  intro R x hcert hscan
  rcases hcert with ⟨bs, ht, hW⟩
  obtain ⟨ws, hws⟩ := hmem bs ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hvalidbits, hchk⟩ := hnode
  have hscanbs : ScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hW]; exact hscan
  have hvalidbs : ValidBigline (bs.toFinset.image (decode 13)) :=
    validBigline_of_validBlocksBits hvalidbits
  have hwf : wfBlocks bs = true := wfBlocks_of_validBlocksBits hvalidbits
  have hq := SizeInterMaskCompute.quickScanMask_true_of_scanInsertionOK hwf hvalidbs hscanbs
  have hcandroot := encode_candCost_mem_candList_nil x hscan.sizeOk
  obtain ⟨hInternal, hTerminal⟩ :=
    checkNodeScanStream_sound (candCost (candList [])) ws hchk
      (encode x, costof (popc (encode x))) hcandroot hq
  by_cases hle : costL bs + costof (popc (encode x)) ≤ 21
  · obtain ⟨⟨pid, child⟩, hatt⟩ := hInternal hle
    simp only [attemptOKMasks, Bool.and_eq_true, decide_eq_true_eq] at hatt
    obtain ⟨⟨hpid, hm'⟩, hse⟩ := hatt
    have hp : permOK 13 (perms.getD pid 0) = true := by
      rw [List.getD_eq_getElem _ _ hpid]
      exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
    set g := posEquiv (by decide : 0 < 13) hp with hg
    have h1 : child.toFinset.image (decode 13) =
        (((encode x) :: bs).toFinset.image (decode 13)).image
          (Finset.map g.toEmbedding) := by
      rw [← setEqB_toFinset hse, image_relabel]
    have hgimg : child.toFinset.image (decode 13) = img g (insert x R) := by
      rw [h1, List.toFinset_cons, image_insert, decode_encode, hW]
    have hrep : MaskCertifiedUnion mem terminalRowOK
        (child.toFinset.image (decode 13)) :=
      Or.inl ⟨child, hm', rfl⟩
    have hmap : PermutationAction.permFamily g (insert x R) =
        child.toFinset.image (decode 13) := by
      rw [E19BiglineBridge.permFamily_eq_img, ← hgimg]
    exact PermutationNoOmission.certOrbit_of_referenceEdge
      (MaskCertifiedUnion mem terminalRowOK) g hrep hmap
  · push_neg at hle
    have hge : 22 ≤ costL bs + costof (popc (encode x)) := by omega
    have htok := hTerminal hge
    have hchild : (encode x :: bs).toFinset.image (decode 13) = insert x R := by
      rw [List.toFinset_cons, image_insert, decode_encode, hW]
    have hrep : MaskCertifiedUnion mem terminalRowOK (insert x R) :=
      Or.inr ⟨encode x :: bs, htok, hchild⟩
    exact PermutationNoOmission.certOrbit_self _ hrep

/-- `hcertvalid` for the union catalog comes for free: internal rows are
well-formed by their stream node, terminal rows by the local oracle. -/
theorem validBigline_of_unionCertifiedScanStream
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × List Nat))}
    (hsat : satOKScanStream (candCost (candList [])) perms mem nodes = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes) :
    ∀ R, MaskCertifiedUnion mem terminalRowOK R → ValidBigline R := by
  intro R hcert
  rcases hcert with ⟨bs, hb, hrep⟩ | ⟨bs, hb, hrep⟩
  · obtain ⟨ws, hws⟩ := hmem bs hb
    have hnode := List.all_eq_true.mp hsat _ hws
    simp only [Bool.and_eq_true] at hnode
    rw [← hrep]
    exact validBigline_of_validBlocksBits hnode.1
  · simp only [terminalRowOK, Bool.and_eq_true] at hb
    rw [← hrep]
    exact validBigline_of_validBlocksBits hb.1

/-- Mask bound for the union oracle: every certified row is a `< 8192` mask list,
which the enumeration endpoint needs as `hbound`. -/
theorem masklt8192_of_unionScanStream
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List (Nat × List Nat))}
    (hsat : satOKScanStream (candCost (candList [])) perms mem nodes = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes) :
    ∀ bs, mem bs = true ∨ terminalRowOK bs = true → ∀ m ∈ bs, m < 8192 := by
  intro bs hb m hm
  have hwf : wfBlocks bs = true := by
    rcases hb with hb | hb
    · obtain ⟨ws, hws⟩ := hmem bs hb
      have hnode := List.all_eq_true.mp hsat _ hws
      simp only [Bool.and_eq_true] at hnode
      exact wfBlocks_of_validBlocksBits hnode.1
    · simp only [terminalRowOK, Bool.and_eq_true] at hb
      exact wfBlocks_of_validBlocksBits hb.1
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true] at hwf
  have := hwf.1 m hm
  simp only [decide_eq_true_eq] at this
  exact this

#print axioms masklt8192_of_unionScanStream

theorem insertSortedNat_perm (a : Nat) (l : List Nat) :
    List.Perm (a :: l) (insertSortedNat a l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons b l ih =>
    unfold insertSortedNat
    by_cases h : a ≤ b
    · rw [if_pos h]
    · rw [if_neg h]
      exact (List.Perm.swap b a l).trans (List.Perm.cons b ih)

theorem sortNatList_perm : ∀ l : List Nat, List.Perm l (sortNatList l)
  | [] => List.Perm.refl _
  | a :: l =>
    (List.Perm.cons a (sortNatList_perm l)).trans (insertSortedNat_perm a (sortNatList l))

#print axioms sortNatList_perm

/-- v2 stream-checker soundness: same recursion shape as v1 but the internal
witness is only a permutation index; the child rows are derived. -/
theorem checkNodeScanStream2_sound {perms : List Nat} {mem : List Nat → Bool} {bs : List Nat}
    {quickScan : List Nat → (Nat × Nat) → Bool} :
    ∀ (cs : List (Nat × Nat)) (ws : List Nat),
      checkNodeScanStream2 perms mem bs quickScan cs ws = true →
      ∀ bc ∈ cs, quickScan bs bc = true →
        (costL bs + bc.2 ≤ 21 → ∃ pid, attemptOKDerived perms mem bs bc.1 pid = true) ∧
        (22 ≤ costL bs + bc.2 → terminalRowOK (bc.1 :: bs) = true) := by
  intro cs
  induction cs with
  | nil => intro _ _ b hb _; simp at hb
  | cons c cs ih =>
    intro ws h b hb hq
    unfold checkNodeScanStream2 at h
    rcases List.mem_cons.mp hb with rfl | hb'
    · rw [if_pos hq] at h
      by_cases hle : costL bs + b.2 ≤ 21
      · rw [if_pos hle] at h
        cases ws with
        | nil => simp at h
        | cons w ws' =>
          simp only [Bool.and_eq_true] at h
          exact ⟨fun _ => ⟨w, h.1⟩, fun hge => absurd hge (by omega)⟩
      · rw [if_neg hle] at h
        simp only [Bool.and_eq_true] at h
        exact ⟨fun hle' => absurd hle' hle, fun _ => h.1⟩
    · by_cases hc : quickScan bs c = true
      · rw [if_pos hc] at h
        by_cases hle : costL bs + c.2 ≤ 21
        · rw [if_pos hle] at h
          cases ws with
          | nil => simp at h
          | cons w ws' =>
            simp only [Bool.and_eq_true] at h
            exact ih ws' h.2 b hb' hq
        · rw [if_neg hle] at h
          simp only [Bool.and_eq_true] at h
          exact ih ws h.2 b hb' hq
      · rw [if_neg hc] at h
        exact ih ws h b hb' hq

/-- v2 stream-format scan coverage over the union catalog.  The witness stream is
a plain list of permutation indices; children are derived by applying the lane
permutation to the insertion rows and canonically sorting — verified externally
on all 2,455,025 internal edges. -/
theorem scanInsertionCoverage_of_satOKScanStream2_union
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStream2 (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes) :
    ∀ R x, CatalogCertifiedMasks mem R → ScanInsertionOK R x →
      PermutationNoOmission.CertOrbit
        (MaskCertifiedUnion mem terminalRowOK) (insert x R) := by
  intro R x hcert hscan
  rcases hcert with ⟨bs, ht, hW⟩
  obtain ⟨ws, hws⟩ := hmem bs ht
  have hnode := List.all_eq_true.mp hsat _ hws
  simp only [Bool.and_eq_true] at hnode
  obtain ⟨hvalidbits, hchk⟩ := hnode
  have hscanbs : ScanInsertionOK (bs.toFinset.image (decode 13)) x := by
    rw [hW]; exact hscan
  have hvalidbs : ValidBigline (bs.toFinset.image (decode 13)) :=
    validBigline_of_validBlocksBits hvalidbits
  have hwf : wfBlocks bs = true := wfBlocks_of_validBlocksBits hvalidbits
  have hq := SizeInterMaskCompute.quickScanMask_true_of_scanInsertionOK hwf hvalidbs hscanbs
  have hcandroot := encode_candCost_mem_candList_nil x hscan.sizeOk
  obtain ⟨hInternal, hTerminal⟩ :=
    checkNodeScanStream2_sound (candCost (candList [])) ws hchk
      (encode x, costof (popc (encode x))) hcandroot hq
  by_cases hle : costL bs + costof (popc (encode x)) ≤ 21
  · obtain ⟨pid, hatt⟩ := hInternal hle
    simp only [attemptOKDerived, Bool.and_eq_true, decide_eq_true_eq] at hatt
    obtain ⟨hpid, hm'⟩ := hatt
    have hp : permOK 13 (perms.getD pid 0) = true := by
      rw [List.getD_eq_getElem _ _ hpid]
      exact List.all_eq_true.mp hperm _ (List.getElem_mem hpid)
    set g := posEquiv (by decide : 0 < 13) hp with hg
    set child := deriveChildRows perms bs (encode x) pid with hchilddef
    have hpermS : List.Perm (sortNatList ((encode x :: bs).map (applyMaskPos 13 (perms.getD pid 0))))
        ((encode x :: bs).map (applyMaskPos 13 (perms.getD pid 0))) :=
      (sortNatList_perm _).symm
    have htf : child.toFinset =
        ((encode x :: bs).map (applyMaskPos 13 (perms.getD pid 0))).toFinset := by
      rw [hchilddef]
      unfold deriveChildRows
      apply Finset.ext
      intro a
      simp only [List.mem_toFinset]
      exact hpermS.mem_iff
    have h1 : child.toFinset.image (decode 13) =
        (((encode x) :: bs).toFinset.image (decode 13)).image
          (Finset.map g.toEmbedding) := by
      rw [htf, image_relabel]
    have hgimg : child.toFinset.image (decode 13) = img g (insert x R) := by
      rw [h1, List.toFinset_cons, image_insert, decode_encode, hW]
    have hrep : MaskCertifiedUnion mem terminalRowOK
        (child.toFinset.image (decode 13)) :=
      Or.inl ⟨child, hm', rfl⟩
    have hmap : PermutationAction.permFamily g (insert x R) =
        child.toFinset.image (decode 13) := by
      rw [E19BiglineBridge.permFamily_eq_img, ← hgimg]
    exact PermutationNoOmission.certOrbit_of_referenceEdge
      (MaskCertifiedUnion mem terminalRowOK) g hrep hmap
  · push_neg at hle
    have hge : 22 ≤ costL bs + costof (popc (encode x)) := by omega
    have htok := hTerminal hge
    have hchild : (encode x :: bs).toFinset.image (decode 13) = insert x R := by
      rw [List.toFinset_cons, image_insert, decode_encode, hW]
    have hrep : MaskCertifiedUnion mem terminalRowOK (insert x R) :=
      Or.inr ⟨encode x :: bs, htok, hchild⟩
    exact PermutationNoOmission.certOrbit_self _ hrep

/-- Glue for the enumeration endpoint: scan coverage over the union catalog.
Internal parents are covered by the v2 stream checker; terminal parents are
vacuous because their cost is already ≥ 22, so no cap-23 scan insertion exists. -/
theorem scanInsertionCoverage_of_satOKScanStream2_unionEndpoint
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStream2 (candCost (candList [])) perms mem nodes = true)
    (hperm : perms.all (permOK 13) = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes) :
    ∀ R x, MaskCertifiedUnion mem terminalRowOK R → ScanInsertionOK R x →
      CompletableBigline.Completable (insert x R) →
      PermutationNoOmission.CertOrbit
        (MaskCertifiedUnion mem terminalRowOK) (insert x R) := by
  intro R x hcert hscan _
  rcases hcert with hcat | hterm
  · exact scanInsertionCoverage_of_satOKScanStream2_union hsat hperm hmem R x hcat hscan
  · exfalso
    rcases hterm with ⟨bs, hb, hrep⟩
    simp only [terminalRowOK, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hvb, hcost22⟩ := hb
    have hwf := wfBlocks_of_validBlocksBits hvb
    have hvalid := validBigline_of_validBlocksBits hvb
    have hcostL : costL bs = costF (bs.toFinset.image (decode 13)) := costL_eq hwf
    have hfam : familyCost (bs.toFinset.image (decode 13)) =
        costF (bs.toFinset.image (decode 13)) :=
      E19BiglineBridge.familyCost_eq_costF _ hvalid.1
    have e3 : familyCost R = costL bs := by
      rw [← hrep, hfam, ← hcostL]
    have hline2 : 2 ≤ lineCost x :=
      BiglineFamilyBasic.lineCost_ge_two_of_size_range x hscan.sizeOk.1 hscan.sizeOk.2
    have hco := hscan.costOk
    omega

/-- v2 `hcertvalid` for the union catalog, as for v1 but over the
permutation-index stream format. -/
theorem validBigline_of_unionCertifiedScanStream2
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStream2 (candCost (candList [])) perms mem nodes = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes) :
    ∀ R, MaskCertifiedUnion mem terminalRowOK R → ValidBigline R := by
  intro R hcert
  rcases hcert with ⟨bs, hb, hrep⟩ | ⟨bs, hb, hrep⟩
  · obtain ⟨ws, hws⟩ := hmem bs hb
    have hnode := List.all_eq_true.mp hsat _ hws
    simp only [Bool.and_eq_true] at hnode
    rw [← hrep]
    exact validBigline_of_validBlocksBits hnode.1
  · simp only [terminalRowOK, Bool.and_eq_true] at hb
    rw [← hrep]
    exact validBigline_of_validBlocksBits hb.1

/-- v2 mask bound for the union oracle. -/
theorem masklt8192_of_unionScanStream2
    {perms : List Nat} {mem : List Nat → Bool}
    {nodes : List (List Nat × List Nat)}
    (hsat : satOKScanStream2 (candCost (candList [])) perms mem nodes = true)
    (hmem : ∀ bs, mem bs = true → ∃ ws, (bs, ws) ∈ nodes) :
    ∀ bs, mem bs = true ∨ terminalRowOK bs = true → ∀ m ∈ bs, m < 8192 := by
  intro bs hb m hm
  have hwf : wfBlocks bs = true := by
    rcases hb with hb | hb
    · obtain ⟨ws, hws⟩ := hmem bs hb
      have hnode := List.all_eq_true.mp hsat _ hws
      simp only [Bool.and_eq_true] at hnode
      exact wfBlocks_of_validBlocksBits hnode.1
    · simp only [terminalRowOK, Bool.and_eq_true] at hb
      exact wfBlocks_of_validBlocksBits hb.1
  simp only [wfBlocks, Bool.and_eq_true, List.all_eq_true] at hwf
  have := hwf.1 m hm
  simp only [decide_eq_true_eq] at this
  exact this

#print axioms validBigline_of_unionCertifiedScanStream2
#print axioms masklt8192_of_unionScanStream2

#print axioms scanInsertionCoverage_of_satOKScanStream2_unionEndpoint

#print axioms checkNodeScanStream2_sound
#print axioms scanInsertionCoverage_of_satOKScanStream2_union

#print axioms validBigline_of_unionCertifiedScanStream

#print axioms checkNodeScanStream_sound
#print axioms scanInsertionCoverage_of_satOKScanStream_union

end SizeInterSat
