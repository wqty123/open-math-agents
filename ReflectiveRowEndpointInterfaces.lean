import ConstructiveRowEndpointInterfaces
import ExactFiveGreedyReflective
import ExactFiveLargeGreedyReflective
import Split12GreedyReflective

/-!
# Reflective constructive row-endpoint interfaces

These propositions isolate the smaller certificate data needed after deterministic color regeneration.
The greedy solvers are untrusted computational oracles: every regenerated payload is still accepted only by
the existing kernel certificate checkers.  The List-based implementations are semantic prototypes, not the
production bitstream implementations.
-/

namespace ReflectiveRowEndpointInterfaces

open Finset
open scoped Classical
open SplitCert
open ExactFiveCertSoundness
open ExactFiveGreedy
open ExactFiveLargeGreedy
open Split12Greedy
open ConstructiveRowEndpointInterfaces

/-- Combined exact-five reflective checker: recompute large colors, rotate and recompute pair colors,
then validate the resulting packed payload with the existing exact-five kernel checker. -/
def exactFiveGreedyReflectiveCertificateOK (rot : Nat) (blocks : List Nat) : Bool :=
  match greedyLargeColors blocks with
  | none => false
  | some largeColors =>
    match greedyPackedPairRotated rot blocks largeColors with
    | none => false
    | some packedPair =>
      exactFivePackedKernelCertificateOK blocks (SplitCert.packFixed 3 largeColors) packedPair

/-- Support-twelve reflective checker: regenerate split colors for the packed-permutation certificate
blocks and validate them with the existing packed row checker. -/
def splitGreedyReflectivePackedRowCertificateOK (w : Nat) (targetBlocks : List Nat) : Bool :=
  let certBlocks := targetBlocks.map (relabelMaskByPackedPerm w)
  match greedyPackedSplitColors certBlocks with
  | none => false
  | some packedColors =>
    splitPackedPermRowCertificateOK w targetBlocks certBlocks packedColors

/-- Exact-five row completeness after color regeneration: only the canonical row, permutation, and
rotation need be supplied externally. -/
def HighPairSupport13ExactFiveReflectiveRowCompleteness : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    LowcliqueCriticalOrHighPairDichotomy.IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    ((Order8LowcliqueOMAAdapter.largeBlocks L).biUnion id).card = 13 →
    6 ≤ (Order8LowcliqueOMAAdapter.largeBlocks L).card →
    (Order8LowcliqueOMAAdapter.largeBlocks L).card ≤ 11 →
    (Order8LowcliqueOMAAdapter.finsetBlockIntersectionGraph (Order8LowcliqueOMAAdapter.largeBlocks L)).Colorable 5 →
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    ∃ (σ : Fin 13 ≃ Fin 13) (blocks : List Nat) (rot : Nat),
      exactFiveGreedyReflectiveCertificateOK rot blocks = true ∧
      blocks.toFinset.image (E19AtomicMask.decode 13) =
        (Order8LowcliqueOMAAdapter.largeBlocks L).image (Finset.map σ.toEmbedding)

theorem exactFiveRowCompleteness_of_reflectiveRowCompleteness
    (hcomplete : HighPairSupport13ExactFiveReflectiveRowCompleteness) :
    HighPairSupport13ExactFiveRowCompleteness := by
  intro L S hpeeled hsize hmax5 hlin hcov hcard55 hsupport13 hm6 hm11 hcolor hhigh
  obtain ⟨σ,blocks,rot,hrefl,htarget⟩ :=
    hcomplete L S hpeeled hsize hmax5 hlin hcov hcard55 hsupport13 hm6 hm11 hcolor hhigh
  rw [exactFiveGreedyReflectiveCertificateOK] at hrefl
  cases hlg : greedyLargeColors blocks with
  | none => simp only [hlg] at hrefl; contradiction
  | some largeColors =>
    simp only [hlg] at hrefl
    cases hpp : greedyPackedPairRotated rot blocks largeColors with
    | none => simp only [hpp] at hrefl; contradiction
    | some packedPair =>
      simp only [hpp] at hrefl
      refine ⟨σ,blocks,SplitCert.packFixed 3 largeColors,packedPair,hrefl,htarget⟩

/-- Hindman row completeness after color regeneration: only the canonical row and permutation/rotation
coded by `w` need be supplied externally. -/
def HindmanSupport12ReflectiveRowCompleteness : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    FiniteH4MasterIntegration.ExactH4Input L →
    ((Order8LowcliqueOMAAdapter.largeBlocks L).biUnion id).card = 12 →
    ∃ (w : Nat) (targetBlocks : List Nat),
      splitGreedyReflectivePackedRowCertificateOK w targetBlocks = true ∧
      targetBlocks.toFinset.image (E19AtomicMask.decode 13) = Order8LowcliqueOMAAdapter.largeBlocks L

theorem hindmanPackedRowCompleteness_of_reflectiveRowCompleteness
    (hcomplete : HindmanSupport12ReflectiveRowCompleteness) :
    HindmanSupport12PackedRowCompleteness := by
  intro L h hsupport12
  obtain ⟨w,targetBlocks,hrefl,htarget⟩ := hcomplete L h hsupport12
  rw [splitGreedyReflectivePackedRowCertificateOK] at hrefl
  cases hg : greedyPackedSplitColors (targetBlocks.map (relabelMaskByPackedPerm w)) with
  | none => simp only [hg] at hrefl; contradiction
  | some packedColors =>
    simp only [hg] at hrefl
    exact ⟨w,targetBlocks,targetBlocks.map (relabelMaskByPackedPerm w),packedColors,hrefl,htarget⟩

#print axioms exactFiveRowCompleteness_of_reflectiveRowCompleteness
#print axioms hindmanPackedRowCompleteness_of_reflectiveRowCompleteness

end ReflectiveRowEndpointInterfaces
