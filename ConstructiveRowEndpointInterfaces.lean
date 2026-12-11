import FiniteH4SupportSplitSharpened
import PackedPermSemantics
import ExactFiveIsomorphicRowTransport

/-!
# Constructive row-endpoint interfaces

These propositions isolate exactly what remains to be supplied by the row censuses.  The semantic
transport from a kernel-checked packed row certificate to the required endpoint coloring is already
proved; no coloring, permutation, puncture, or completion geometry remains in these interfaces.
-/

namespace ConstructiveRowEndpointInterfaces

open Finset
open scoped Classical
open SplitCert
open ExactFiveCertSoundness
open FiniteH4MasterIntegration
open FiniteH4SupportSplitIntegration
open FiniteH4SupportSplitSharpened
open Order8LowcliqueOMAAdapter
open E19AtomicMask
open LowcliqueCriticalOrHighPairDichotomy

/-- Remaining support-twelve Hindman census obligation: every exact-H4 support-twelve family has
some packed-permutation row certificate whose target masks are exactly its large blocks. -/
def HindmanSupport12PackedRowCompleteness : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ExactH4Input L →
    ((largeBlocks L).biUnion id).card = 12 →
    ∃ (w : Nat) (targetBlocks certBlocks : List Nat) (packedColors : Nat),
      splitPackedPermRowCertificateOK w targetBlocks certBlocks packedColors = true ∧
      targetBlocks.toFinset.image (decode 13) = largeBlocks L

/-- Packed row completeness implies the support-twelve Hindman endpoint. -/
theorem hindmanSupport12Endpoint_of_packedRowCompleteness
    (hcomplete : HindmanSupport12PackedRowCompleteness) :
    HindmanSupport12Endpoint := by
  intro L h hsupport12
  obtain ⟨w,targetBlocks,certBlocks,packedColors,hrowcert,htarget⟩ :=
    hcomplete L h hsupport12
  exact PackedPermSemantics.exists_fin13SubtypeColoring_of_packedRowCertificate
    L w targetBlocks certBlocks packedColors hrowcert htarget h.hsize h.hlin h.hcov

/-- Exact-five row certificates can also close the support-twelve lane directly.  This is a
proper-coloring route, not the Hindman split-coloring route: the completion-family certificate
already covers the star pairs incident with the unsupported thirteenth vertex. -/
def HindmanSupport12ExactFiveRowCompleteness : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ExactH4Input L →
    ((largeBlocks L).biUnion id).card = 12 →
    ∃ (σ : Fin 13 ≃ Fin 13) (blocks : List Nat) (packedLarge packedPair : Nat),
      exactFivePackedKernelCertificateOK blocks packedLarge packedPair = true ∧
      blocks.toFinset.image (decode 13) =
        (largeBlocks L).image (Finset.map σ.toEmbedding)

/-- Packed exact-five row completeness implies the support-twelve Hindman endpoint. -/
theorem hindmanSupport12Endpoint_of_exactFiveRowCompleteness
    (hcomplete : HindmanSupport12ExactFiveRowCompleteness) :
    HindmanSupport12Endpoint := by
  intro L h hsupport12
  obtain ⟨σ,blocks,packedLarge,packedPair,hrowcert,htarget⟩ :=
    hcomplete L h hsupport12
  exact ExactFiveIsomorphicRowTransport.exists_subtype_coloring_of_isomorphicPackedExactFiveRowCertificate
    L σ blocks packedLarge packedPair hrowcert htarget h.hsize h.hlin h.hcov

/-- Remaining support-thirteen highpair census obligation: every instance satisfying the sharpened
highpair endpoint hypotheses has a packed exact-five row certificate whose masks are exactly its
large blocks. -/
def HighPairSupport13ExactFiveRowCompleteness : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    ((largeBlocks L).biUnion id).card = 13 →
    6 ≤ (largeBlocks L).card →
    (largeBlocks L).card ≤ 11 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    ∃ (σ : Fin 13 ≃ Fin 13) (blocks : List Nat) (packedLarge packedPair : Nat),
      exactFivePackedKernelCertificateOK blocks packedLarge packedPair = true ∧
      blocks.toFinset.image (decode 13) =
        (largeBlocks L).image (Finset.map σ.toEmbedding)

/-- Packed exact-five row completeness implies the sharpened support-thirteen highpair endpoint. -/
theorem highPairSupport13ColorableEndpoint_of_exactFiveRowCompleteness
    (hcomplete : HighPairSupport13ExactFiveRowCompleteness) :
    HighPairColorableSupport13ColorableEndpoint := by
  intro L S hpeeled hsize hmax5 hlin hcov hcard55 hsupport13 hm6 hm11 hcolor hhigh
  obtain ⟨σ,blocks,packedLarge,packedPair,hrowcert,htarget⟩ :=
    hcomplete L S hpeeled hsize hmax5 hlin hcov hcard55 hsupport13 hm6 hm11 hcolor hhigh
  exact ExactFiveIsomorphicRowTransport.exists_subtype_coloring_of_isomorphicPackedExactFiveRowCertificate
    L σ blocks packedLarge packedPair hrowcert htarget hsize hlin hcov

#print axioms hindmanSupport12Endpoint_of_packedRowCompleteness
#print axioms hindmanSupport12Endpoint_of_exactFiveRowCompleteness
#print axioms highPairSupport13ColorableEndpoint_of_exactFiveRowCompleteness

end ConstructiveRowEndpointInterfaces
