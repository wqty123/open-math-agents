import CompletableDenseEnumerationBridge

/-!
# Row-aware completable dense enumeration bridge

The catalog contains many internal, nonterminal states.  Terminal coloring only needs to
apply to representatives that can actually be returned by dense enumeration, namely those
that are themselves dense targets.  This generalized bridge therefore separates the
catalog membership predicate from the terminal-row predicate.
-/

namespace CompletableDenseEnumerationRowBridge

open Finset
open scoped Classical
open FiniteH4MasterIntegration
open Order8LowcliqueOMAAdapter
open BiglineFamilyBasic SizeInterScanSemantics PermutationNoOmission
open ExactH4BiglineExtraction ExactH4CompletionReconstruction
open FiniteH4CanonicalCertificateInterface
open SizeInterSat
open E19Split E19AtomicMask
open CompletableScanCoverage CompletableBigline

/-- Completable scan-complete mask-direct enumeration yields the canonical enumeration
endpoint for any row predicate that includes all dense-target catalog representatives. -/
theorem denseCanonicalEnumeration_of_completableScanCoverage_rows
    (mem : List Nat → Bool) (RowOK : List Nat → Prop)
    (hroot : CatalogCertifiedMasks mem ∅)
    (hcertvalid : ∀ R, CatalogCertifiedMasks mem R → ValidBigline R)
    (hcover : ∀ R x, CatalogCertifiedMasks mem R → ScanInsertionOK R x →
      CompletableBigline.Completable (insert x R) →
      CertOrbit (CatalogCertifiedMasks mem) (insert x R))
    (hbound : ∀ bs, mem bs = true → ∀ m ∈ bs, m < 8192)
    (hrowok : ∀ bs, mem bs = true →
      CompletableBigline.DenseTarget (bs.toFinset.image (decode 13)) → RowOK bs) :
    DenseCanonicalEnumerationEndpoint RowOK := by
  intro L hinput
  have hcomp : CompletableBigline.Completable (largeBlocks L) :=
    completable_largeBlocks_of_exactH4Input hinput
  have horbit : CertOrbit (CatalogCertifiedMasks mem) (largeBlocks L) :=
    all_completable_certOrbit_of_scanInsertionCoverage
      (CatalogCertifiedMasks mem) hroot hcertvalid hcover (largeBlocks L) hcomp
  rcases horbit with ⟨R, hR, e, he⟩
  rcases hR with ⟨large, hmem, hrep⟩
  have hdenseL : CompletableBigline.DenseTarget (largeBlocks L) :=
    denseTarget_largeBlocks_of_exactH4Input hinput
  have hdenseperm : CompletableBigline.DenseTarget (PermutationAction.permFamily e R) := by
    rw [he]
    exact hdenseL
  have hdenseR : CompletableBigline.DenseTarget R :=
    (denseTarget_permFamily_iff e R).mp hdenseperm
  have hdenseMasks : CompletableBigline.DenseTarget (large.toFinset.image (decode 13)) := by
    rw [hrep]
    exact hdenseR
  have hrow : RowOK large := hrowok large hmem hdenseMasks
  refine ⟨large, hrow, e, ?_⟩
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

#print axioms denseCanonicalEnumeration_of_completableScanCoverage_rows

end CompletableDenseEnumerationRowBridge
