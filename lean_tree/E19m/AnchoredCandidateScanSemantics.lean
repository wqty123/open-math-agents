import E19m.AnchoredQuickCandidateCompleteness
import E19m.HighcliqueLegalityPermutation

/-!
Semantics of the anchored proofcert candidate scan.

The binary certificate does not scan all 3--5 subsets at every trie node.  It scans only the
finite candidate list computed once from the anchored core, then applies the quick legality test
against the current state.  This file proves that this restricted scan semantics is sufficient
for the coordinate-independent highclique `legalStepProp`.
-/

namespace E19AnchoredCandidateScanSemantics

open E19AnchoredCoordinateLifting
open E19AnchoredLegalityMonotonicity
open E19AnchoredQuickCandidateCompleteness
open E19HighcliqueCandidates
open E19HighcliqueLegalityPermutation
open E19HighcliqueLegality

/-- Canonical saturation when the scan is restricted to the initial core-relative candidate
list.  The conclusion is the same permuted-insert shape as the real anchored witness stream. -/
def candidateRestrictedCanonicalStepProp {ι : Type*}
    (states : ι → Finset (Finset (Fin 13)))
    (coreOf : ι → Finset (Finset (Fin 13))) : Prop :=
  ∀ (i : ι) (B : Finset (Fin 13)),
    B ∈ candidateBlocks (coreOf i) →
    E19AnchoredLegalityMonotonicity.QuickLegalHighclique (states i) B → B ∉ states i →
      ∃ (i' : ι) (σ : Fin 13 ≃ Fin 13),
        states i' = (insert B (states i)).image (Finset.map σ.toEmbedding)

/-- Initial-candidate restriction is complete for quick-legal fresh additions. -/
theorem canonicalStepProp_of_candidateRestricted
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (coreOf : ι → Finset (Finset (Fin 13)))
    (hcore : ∀ i : ι, coreOf i ⊆ states i)
    (hscan : candidateRestrictedCanonicalStepProp states coreOf) :
    canonicalStepProp states E19AnchoredLegalityMonotonicity.QuickLegalHighclique := by
  intro i B hquick hnot
  apply hscan i B _ hquick hnot
  exact mem_candidateBlocks_of_quickLegalHighclique_of_core_subset
    (coreOf i) (states i) B (hcore i) hnot hquick

/-- Final compression of the proofcert scan obligation: candidate-restricted quick canonical
saturation suffices for the full highclique legality step used by the end-to-end interface. -/
theorem legalStepProp_highclique_of_candidateRestrictedQuick
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (coreOf : ι → Finset (Finset (Fin 13))) (T : ℕ)
    (hcore : ∀ i : ι, coreOf i ⊆ states i)
    (hscan : candidateRestrictedCanonicalStepProp states coreOf) :
    AnchoredInduction.legalStepProp states (LegalHighclique T) := by
  apply legalStepProp_highclique_of_canonicalQuick states T
  exact canonicalStepProp_of_candidateRestricted states coreOf hcore hscan

#print axioms legalStepProp_highclique_of_candidateRestrictedQuick
#print axioms canonicalStepProp_of_candidateRestricted

end E19AnchoredCandidateScanSemantics
