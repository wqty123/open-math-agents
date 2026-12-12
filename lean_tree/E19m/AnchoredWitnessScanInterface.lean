import E19m.AnchoredCandidateScanSemantics
import E19m.AnchoredWitnessSemantics

/-!
Single-step witness semantics for anchored saturation bitstreams.

This is the exact semantic content of one saturation witness row: the row applies a core-fixing
vertex permutation to the hypothetical child extension tuple, and the result is an existing trie
node.  The theorem below lifts that row-level statement to the candidate-restricted canonical
scan predicate, and hence to the full highclique `legalStepProp` through the previously proved
candidate-completeness and coordinate-lifting bridges.
-/

namespace E19AnchoredWitnessScanInterface

open E19AnchoredCandidateScanSemantics
open E19AnchoredWitnessSemantics
open E19AnchoredLegalityMonotonicity
open E19HighcliqueCandidates
open E19HighcliqueLegality
open E19HighcliqueLegalityPermutation

/-- Row-level semantics of the saturation witness stream.  `coreOf i` is the fixed anchored
core and `extOf i` is the finite extension family represented by trie node `i`. -/
def witnessScanProp {ι : Type*}
    (states : ι → Finset (Finset (Fin 13)))
    (coreOf extOf : ι → Finset (Finset (Fin 13))) : Prop :=
  ∀ (i : ι) (B : Finset (Fin 13)),
    B ∈ candidateBlocks (coreOf i) →
    E19AnchoredLegalityMonotonicity.QuickLegalHighclique (states i) B → B ∉ states i →
      ∃ (i' : ι) (σ : Fin 13 ≃ Fin 13),
        CoreInvariant (coreOf i) σ ∧
        coreOf i' = coreOf i ∧
        extOf i' = (insert B (extOf i)).image (Finset.map σ.toEmbedding)

/-- Core-fixing extension-tuple witnesses are exactly canonical permuted insertion steps. -/
theorem candidateRestrictedCanonicalStepProp_of_witnessScan
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (coreOf extOf : ι → Finset (Finset (Fin 13)))
    (hstate : ∀ i : ι, states i = coreOf i ∪ extOf i)
    (hwit : witnessScanProp states coreOf extOf) :
    candidateRestrictedCanonicalStepProp states coreOf := by
  intro i B hcand hquick hnot
  obtain ⟨i',σ,hcoreinv,hcoresame,hext⟩ := hwit i B hcand hquick hnot
  refine ⟨i',σ,?_⟩
  calc
    states i' = coreOf i' ∪ extOf i' := hstate i'
    _ = coreOf i ∪ (insert B (extOf i)).image (Finset.map σ.toEmbedding) := by
      rw [hcoresame, hext]
    _ = (coreOf i ∪ insert B (extOf i)).image (Finset.map σ.toEmbedding) := by
      rw [image_core_union_ext_of_coreInvariant (coreOf i) (insert B (extOf i)) σ hcoreinv]
    _ = (insert B (coreOf i ∪ extOf i)).image (Finset.map σ.toEmbedding) := by
      have hunion : coreOf i ∪ insert B (extOf i) = insert B (coreOf i ∪ extOf i) := by
        ext x
        simp
      rw [hunion]
    _ = (insert B (states i)).image (Finset.map σ.toEmbedding) := by
      rw [← hstate i]

/-- End-to-end single-step compression: row-level bitstream witness semantics implies the full
highclique legality step required by the proofcert interface. -/
theorem legalStepProp_highclique_of_witnessScan
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (coreOf extOf : ι → Finset (Finset (Fin 13))) (T : ℕ)
    (hstate : ∀ i : ι, states i = coreOf i ∪ extOf i)
    (hcoresubset : ∀ i : ι, coreOf i ⊆ states i)
    (hwit : witnessScanProp states coreOf extOf) :
    AnchoredInduction.legalStepProp states (LegalHighclique T) := by
  apply legalStepProp_highclique_of_candidateRestrictedQuick states coreOf T hcoresubset
  exact candidateRestrictedCanonicalStepProp_of_witnessScan states coreOf extOf hstate hwit

#print axioms legalStepProp_highclique_of_witnessScan
#print axioms candidateRestrictedCanonicalStepProp_of_witnessScan

end E19AnchoredWitnessScanInterface
