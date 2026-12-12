import ExactH4CompletionReconstruction
import ExactH4EnumerationInterface
import FiniteH4CanonicalCertificateInterface
import SizeInterSatInterface

/-!
# From DVFEC scan coverage to dense canonical enumeration

This bridge eliminates the ordering and pair-completion mismatch between the enumeration
certificate and finite-H4 canonical rows.  If scan-complete DVFEC enumeration covers the
large-block family of an exact H4 input, then the same mask row is a canonical large-row
whose computational pair-completion relabels exactly to the input.
-/

namespace FiniteH4DenseEnumerationBridge

open Finset
open scoped Classical
open FiniteH4MasterIntegration
open Order8LowcliqueOMAAdapter
open BiglineFamilyBasic SizeInterScanSemantics PermutationNoOmission
open ExactH4BiglineExtraction ExactH4CompletionReconstruction
open FiniteH4CanonicalCertificateInterface
open SizeInterSat
open E19Split E19AtomicMask

/-- Scan-complete mask-direct enumeration yields exactly the canonical enumeration endpoint
used by the finite-H4 certificate interface. -/
theorem denseCanonicalEnumeration_of_scanCoverage
    (mem : List Nat → Bool)
    (hroot : CatalogCertifiedMasks mem ∅)
    (hcertvalid : ∀ R, CatalogCertifiedMasks mem R → ValidBigline R)
    (hcover : ∀ R x, CatalogCertifiedMasks mem R → ScanInsertionOK R x →
      CertOrbit (CatalogCertifiedMasks mem) (insert x R))
    (hbound : ∀ bs, mem bs = true → ∀ m ∈ bs, m < 8192) :
    DenseCanonicalEnumerationEndpoint (fun bs => mem bs = true) := by
  intro L hinput
  obtain ⟨R,hR,e,he⟩ := ExactH4EnumerationInterface.exists_certified_representative_of_exactH4
    (CatalogCertifiedMasks mem) hroot hcertvalid hcover hinput
  rcases hR with ⟨large, hmem, hrep⟩
  refine ⟨large, hmem, e, ?_⟩
  have hlgimg : largeBlocks L = R.image (Finset.map e.toEmbedding) := by
    rw [← he, E19BiglineBridge.permFamily_eq_img]
  have hsem : L = semanticPairCompletion (largeBlocks L) := by
    exact exactH4_eq_largeBlocks_union_uncoveredPairLines hinput
  calc
    L = semanticPairCompletion (largeBlocks L) := hsem
    _ = semanticPairCompletion (R.image (Finset.map e.toEmbedding)) := by rw [hlgimg]
    _ = (semanticPairCompletion R).image (Finset.map e.toEmbedding) :=
      semanticPairCompletion_image_equiv e R
    _ = ((completeBlocks 13 large).toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rw [image_decode_completeBlocks_maskList large R (hbound large hmem) hrep]

/-- Completable-scan version of the same enumeration endpoint.  This matches the
production certificate: all internal transitions are covered, while terminal children
that cannot complete because of cost/support are excluded by the generic completability
interface. -/
theorem denseCanonicalEnumeration_of_completableScanCoverage
    (mem : List Nat → Bool)
    (hroot : CatalogCertifiedMasks mem ∅)
    (hcertvalid : ∀ R, CatalogCertifiedMasks mem R → ValidBigline R)
    (hcover : ∀ R x, CatalogCertifiedMasks mem R → ScanInsertionOK R x →
      CompletableBigline.Completable (insert x R) → CertOrbit (CatalogCertifiedMasks mem) (insert x R))
    (hbound : ∀ bs, mem bs = true → ∀ m ∈ bs, m < 8192) :
    DenseCanonicalEnumerationEndpoint (fun bs => mem bs = true) := by
  intro L hinput
  obtain ⟨R,hR,e,he⟩ := ExactH4EnumerationInterface.exists_certified_representative_of_exactH4_completable
    (CatalogCertifiedMasks mem) hroot hcertvalid hcover hinput
  rcases hR with ⟨large, hmem, hrep⟩
  refine ⟨large, hmem, e, ?_⟩
  have hlgimg : largeBlocks L = R.image (Finset.map e.toEmbedding) := by
    rw [← he, E19BiglineBridge.permFamily_eq_img]
  have hsem : L = semanticPairCompletion (largeBlocks L) := by
    exact exactH4_eq_largeBlocks_union_uncoveredPairLines hinput
  calc
    L = semanticPairCompletion (largeBlocks L) := hsem
    _ = semanticPairCompletion (R.image (Finset.map e.toEmbedding)) := by rw [hlgimg]
    _ = (semanticPairCompletion R).image (Finset.map e.toEmbedding) :=
      semanticPairCompletion_image_equiv e R
    _ = ((completeBlocks 13 large).toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rw [image_decode_completeBlocks_maskList large R (hbound large hmem) hrep]

/-- Dense-row filtered enumeration endpoint.  The membership oracle may contain extra
low-support terminal rows needed by the unpruned witness stream, but the terminal
colouring endpoint is required only for rows whose semantic support is at least 12.
This separation is important: it lets enumeration use the simple full stream without
forcing irrelevant terminal branches to carry colouring certificates. -/
theorem denseCanonicalEnumeration_of_completableScanCoverage_denseRows
    (mem : List Nat → Bool)
    (hroot : CatalogCertifiedMasks mem ∅)
    (hcertvalid : ∀ R, CatalogCertifiedMasks mem R → ValidBigline R)
    (hcover : ∀ R x, CatalogCertifiedMasks mem R → ScanInsertionOK R x →
      CompletableBigline.Completable (insert x R) → CertOrbit (CatalogCertifiedMasks mem) (insert x R))
    (hbound : ∀ bs, mem bs = true → ∀ m ∈ bs, m < 8192) :
    DenseCanonicalEnumerationEndpoint (fun bs => mem bs = true ∧
      12 ≤ (CompletableBigline.support (bs.toFinset.image (decode 13))).card) := by
  intro L hinput
  obtain ⟨R,hR,e,he⟩ := ExactH4EnumerationInterface.exists_certified_representative_of_exactH4_completable
    (CatalogCertifiedMasks mem) hroot hcertvalid hcover hinput
  rcases hR with ⟨large, hmem, hrep⟩
  have hdenseL := denseTarget_largeBlocks_of_exactH4Input hinput
  have hdensePerm : CompletableBigline.DenseTarget (PermutationAction.permFamily e R) := by
    rwa [he]
  have hdenseR : CompletableBigline.DenseTarget R :=
    (CompletableBigline.denseTarget_permFamily_iff e R).mp hdensePerm
  have hsuppLarge : 12 ≤ (CompletableBigline.support (large.toFinset.image (decode 13))).card := by
    rw [hrep]
    exact hdenseR.2
  refine ⟨large, ⟨hmem, hsuppLarge⟩, e, ?_⟩
  have hlgimg : largeBlocks L = R.image (Finset.map e.toEmbedding) := by
    rw [← he, E19BiglineBridge.permFamily_eq_img]
  have hsem : L = semanticPairCompletion (largeBlocks L) := by
    exact exactH4_eq_largeBlocks_union_uncoveredPairLines hinput
  calc
    L = semanticPairCompletion (largeBlocks L) := hsem
    _ = semanticPairCompletion (R.image (Finset.map e.toEmbedding)) := by rw [hlgimg]
    _ = (semanticPairCompletion R).image (Finset.map e.toEmbedding) :=
      semanticPairCompletion_image_equiv e R
    _ = ((completeBlocks 13 large).toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rw [image_decode_completeBlocks_maskList large R (hbound large hmem) hrep]

/-- Enumeration endpoint for the union catalog.  `hbound` deliberately applies to both
internal and terminal row streams; the returned `RowOK` additionally filters semantic
dense support, so irrelevant low-support terminal rows need no colouring certificate. -/
theorem denseCanonicalEnumeration_of_completableScanCoverage_union
    (mem term : List Nat → Bool)
    (hroot : CatalogCertifiedMasks mem ∅)
    (hcertvalid : ∀ R, MaskCertifiedUnion mem term R → ValidBigline R)
    (hcover : ∀ R x, MaskCertifiedUnion mem term R → ScanInsertionOK R x →
      CompletableBigline.Completable (insert x R) → CertOrbit (MaskCertifiedUnion mem term) (insert x R))
    (hbound : ∀ bs, mem bs = true ∨ term bs = true → ∀ m ∈ bs, m < 8192) :
    DenseCanonicalEnumerationEndpoint (fun bs => (mem bs = true ∨ term bs = true) ∧
      12 ≤ (CompletableBigline.support (bs.toFinset.image (decode 13))).card) := by
  intro L hinput
  have hrootU : MaskCertifiedUnion mem term ∅ := Or.inl hroot
  obtain ⟨R,hR,e,he⟩ := ExactH4EnumerationInterface.exists_certified_representative_of_exactH4_completable
    (MaskCertifiedUnion mem term) hrootU hcertvalid hcover hinput
  obtain ⟨large, hrowU, hrep⟩ :
      ∃ large, (mem large = true ∨ term large = true) ∧
        large.toFinset.image (decode 13) = R := by
    rcases hR with hcat | hterm
    · rcases hcat with ⟨b, hb, hbrep⟩
      exact ⟨b, Or.inl hb, hbrep⟩
    · rcases hterm with ⟨b, hb, hbrep⟩
      exact ⟨b, Or.inr hb, hbrep⟩
  have hdenseL := denseTarget_largeBlocks_of_exactH4Input hinput
  have hdensePerm : CompletableBigline.DenseTarget (PermutationAction.permFamily e R) := by
    rwa [he]
  have hdenseR : CompletableBigline.DenseTarget R :=
    (CompletableBigline.denseTarget_permFamily_iff e R).mp hdensePerm
  have hsuppLarge : 12 ≤ (CompletableBigline.support (large.toFinset.image (decode 13))).card := by
    rw [hrep]
    exact hdenseR.2
  refine ⟨large, ⟨hrowU, hsuppLarge⟩, e, ?_⟩
  have hlgimg : largeBlocks L = R.image (Finset.map e.toEmbedding) := by
    rw [← he, E19BiglineBridge.permFamily_eq_img]
  have hsem : L = semanticPairCompletion (largeBlocks L) := by
    exact exactH4_eq_largeBlocks_union_uncoveredPairLines hinput
  calc
    L = semanticPairCompletion (largeBlocks L) := hsem
    _ = semanticPairCompletion (R.image (Finset.map e.toEmbedding)) := by rw [hlgimg]
    _ = (semanticPairCompletion R).image (Finset.map e.toEmbedding) :=
      semanticPairCompletion_image_equiv e R
    _ = ((completeBlocks 13 large).toFinset.image (decode 13)).image
        (Finset.map e.toEmbedding) := by
      rw [image_decode_completeBlocks_maskList large R
        (hbound large hrowU) hrep]

#print axioms denseCanonicalEnumeration_of_completableScanCoverage_union

#print axioms denseCanonicalEnumeration_of_completableScanCoverage_denseRows

#print axioms denseCanonicalEnumeration_of_completableScanCoverage

#print axioms denseCanonicalEnumeration_of_scanCoverage

end FiniteH4DenseEnumerationBridge
