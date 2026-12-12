import ExactH4CompletionReconstruction
import FiniteH4CanonicalCertificateInterface
import SizeInterSatInterface
import CompletableScanCoverage

/-!
# Dense enumeration endpoint from completable scan coverage

This is the production-strength version of
`denseCanonicalEnumeration_of_scanCoverage`: scan branches that cannot complete to a
dense feasible target do not need certificate edges.  In particular, terminal children
with support below 12 are outside the required coverage scope.
-/

namespace CompletableDenseEnumerationBridge

open Finset
open scoped Classical
open FiniteH4MasterIntegration
open Order8LowcliqueOMAAdapter
open BiglineFamilyBasic SizeInterScanSemantics PermutationNoOmission
open ExactH4BiglineExtraction ExactH4CompletionReconstruction
open FiniteH4CanonicalCertificateInterface
open SizeInterSat
open E19Split E19AtomicMask
open CompletableScanCoverage

/-- Completable scan-complete mask-direct enumeration yields the canonical enumeration
endpoint.  The `hcover` obligation is semantically unchanged, but the surrounding
no-omission induction now requires it only on branches that can still complete to a
dense target. -/
theorem denseCanonicalEnumeration_of_completableScanCoverage
    (mem : List Nat → Bool)
    (hroot : CatalogCertifiedMasks mem ∅)
    (hcertvalid : ∀ R, CatalogCertifiedMasks mem R → ValidBigline R)
    (hcover : ∀ R x, CatalogCertifiedMasks mem R → ScanInsertionOK R x →
      CompletableBigline.Completable (insert x R) →
      CertOrbit (CatalogCertifiedMasks mem) (insert x R))
    (hbound : ∀ bs, mem bs = true → ∀ m ∈ bs, m < 8192) :
    DenseCanonicalEnumerationEndpoint (fun bs => mem bs = true) := by
  intro L hinput
  have hcomp : CompletableBigline.Completable (largeBlocks L) :=
    completable_largeBlocks_of_exactH4Input hinput
  have horbit : CertOrbit (CatalogCertifiedMasks mem) (largeBlocks L) :=
    all_completable_certOrbit_of_scanInsertionCoverage
      (CatalogCertifiedMasks mem) hroot hcertvalid hcover (largeBlocks L) hcomp
  rcases horbit with ⟨R, hR, e, he⟩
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

#print axioms denseCanonicalEnumeration_of_completableScanCoverage

end CompletableDenseEnumerationBridge
