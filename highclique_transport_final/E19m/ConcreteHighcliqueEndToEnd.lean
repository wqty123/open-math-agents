import E19m.ConcreteHighcliqueReachability
import E19m.TerminalColoringBridge
import E19m.PermutationInvariance

/-!
Proofcert-agnostic end-to-end highclique interface.

Anchored enumeration reachability reduces the ambient large family to a represented terminal
state.  If every support-valid represented state has a terminal certificate coloring, the
certificate transports back along the vertex permutation and restricts to the exact OMA proper
coloring predicate.
-/

namespace E19ConcreteHighcliqueEndToEnd

open E19ConcreteHighcliqueReachability
open E19HighcliqueLegality
open E19TerminalColoringBridge
open E19PermutationInvariance

/-- End-to-end highclique reduction.  The remaining certificate obligations are exactly
`hstep` (one-step anchored saturation), `hanchors` (fifteen root cores), and `hterm`
(a terminal certificate for every support-valid represented state). -/
theorem coverProperColoring_of_highclique_enumeration
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (hstep : AnchoredInduction.legalStepProp states E19HighcliqueLegality.Legal)
    (hanchors : ∀ ci : Fin 15, ∃ i0 : ι,
      states i0 = E19HighcliqueCensusTransport.coreCanonicalFamily ci)
    (hterm : ∀ i : ι,
      12 ≤ ((states i).biUnion id).card → TerminalCertificateColoring (states i))
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hsizeLarge : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    CoverProperColoring L := by
  obtain ⟨i, e, hstate⟩ := exists_represented_large_family_of_highclique_enumeration_concrete
    states hstep hanchors L C T hC hsub hsizeLarge hlinL hcost hsupport hT12 hlinC hpairC
  let Hlarge := L.filter fun b => 3 ≤ b.card
  have hsuppState : 12 ≤ ((states i).biUnion id).card := by
    have hpermcard : ((states i).biUnion id).card = (Hlarge.biUnion id).card := by
      change ((states i).biUnion id).card = ((L.filter fun b => 3 ≤ b.card).biUnion id).card
      rw [hstate]
      change (supportFamily (imgFamily e (L.filter fun b => 3 ≤ b.card))).card =
        (supportFamily (L.filter fun b => 3 ≤ b.card)).card
      exact support_imgFamily_card e (L.filter fun b => 3 ≤ b.card)
    have hsupportH : (Hlarge.biUnion id).card = T := hsupport
    omega
  have hcertState : TerminalCertificateColoring (states i) := hterm i hsuppState
  have hcertLarge : TerminalCertificateColoring Hlarge := by
    apply terminalCertificateColoring_of_image Hlarge e
    rw [← hstate]
    exact hcertState
  exact coverProperColoring_of_terminalCertificate L Hlarge rfl hsizeL hlinL hcertLarge

#print axioms coverProperColoring_of_highclique_enumeration

end E19ConcreteHighcliqueEndToEnd
