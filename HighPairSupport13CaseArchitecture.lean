import FiniteH4SupportSplitIntegration
import FiniteH4SupportSplitSharpened
import LowcliqueSupport13HighPairCases
import ExactFivePairCertificateGlue

/-!
# Support-thirteen high-pair r1/r2 architecture

The support-thirteen high-pair lane splits locally into r1 and r2.  This file packages the two
constructive endpoints separately: r1 is left to the enlarged-Hindman interface, while r2 is
required to produce an exact-five pair certificate.  The certificate then plugs into the verified
exact-five/pair-edge glue.
-/

namespace HighPairSupport13CaseArchitecture

open Finset
open scoped Classical
open LowcliqueHighPairLocalCases
open LowcliqueSupport13HighPairCases
open FiniteH4SupportSplitIntegration
open ExactFivePairCertificateGlue
open Order8LowcliqueOMAAdapter

/-- r1 constructive endpoint: the unique incident large block is handled by enlarged Hindman. -/
def HindmanR1HighPairEndpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    LowcliqueCriticalOrHighPairDichotomy.IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    ∀ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card →
    largeRep L v = 1 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- r2 exact-five certificate endpoint.  This is stronger than a bare coloring endpoint: it asks
for the explicit large/pair certificate shape validated by `ExactFivePairCertificateGlue`. -/
def ExactFiveR2CertificateEndpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    LowcliqueCriticalOrHighPairDichotomy.IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    ∀ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card →
    largeRep L v = 2 → pairDeg L v = 8 →
    ∃ _cert : ExactFivePairCertificate L, True

/-- Combine the r1 and r2 constructive endpoints into the support-thirteen high-pair endpoint. -/
theorem highPairColorableSupport13Endpoint_of_r1Hindman_of_r2ExactFiveCertificate
    (hr1 : HindmanR1HighPairEndpoint)
    (hr2 : ExactFiveR2CertificateEndpoint) :
    HighPairColorableSupport13Endpoint := by
  intro L S hpeeled hsize hle5 hlin hcov hsupport13 hcolor hp
  obtain ⟨v, hv⟩ := hp
  have hcases := highPair_support13_r1_or_r2 L S hpeeled.1 hsize hle5 hlin hcov hsupport13 hv
  rcases hcases with hcase1 | hcase2
  · exact hr1 L S hpeeled hsize hle5 hlin hcov hsupport13 hcolor v hv hcase1.1
  · obtain ⟨cert, -⟩ := hr2 L S hpeeled hsize hle5 hlin hcov hsupport13 hcolor v hv hcase2.1 hcase2.2
    exact exists_subtype_certificateColor L hsize cert

/-- The same combination also instantiates the sharpened integration's explicitly colorable
high-pair endpoint. -/
theorem highPairColorableSupport13ColorableEndpoint_of_r1Hindman_of_r2ExactFiveCertificate
    (hr1 : HindmanR1HighPairEndpoint)
    (hr2 : ExactFiveR2CertificateEndpoint) :
    FiniteH4SupportSplitSharpened.HighPairColorableSupport13ColorableEndpoint := by
  intro L S hpeeled hsize hle5 hlin hcov _hcard55 hsupport13 _hm6 _hm11 hcolor hp
  exact highPairColorableSupport13Endpoint_of_r1Hindman_of_r2ExactFiveCertificate hr1 hr2
    L S hpeeled hsize hle5 hlin hcov hsupport13 hcolor hp

#print axioms highPairColorableSupport13Endpoint_of_r1Hindman_of_r2ExactFiveCertificate
#print axioms highPairColorableSupport13ColorableEndpoint_of_r1Hindman_of_r2ExactFiveCertificate

end HighPairSupport13CaseArchitecture
