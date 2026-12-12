import E19m.HighcliqueReachabilitySkeleton

/-!
Complete conditional interface for the highclique branch.

The remaining certificate artifact has exactly two semantic obligations:
1. its states are saturated under `LegalHighclique` one-block extensions and contain the fifteen
   anchored representative cores;
2. every enumerated state has a terminal large/pair-edge colouring certificate.

Given those, this file proves the exact cover proper-colouring conclusion for every concrete
highclique input.
-/

namespace E19HighcliqueProofcertInterface

open E19HighcliqueReachabilitySkeleton
open E19HighcliqueLegality
open E19TerminalColoringBridge

theorem coverProperColoring_of_highclique_proofcert
    {ι : Type*} (states : ι → Finset (Finset (Fin 13))) (T : ℕ)
    (hstep : AnchoredInduction.legalStepProp states (LegalHighclique T))
    (hanchors : ∀ ci : Fin 15, ∃ i0 : ι,
      states i0 = E19HighcliqueCensusTransport.coreCanonicalFamily ci)
    (hterm : ∀ i : ι, ((states i).biUnion id).card = T →
      TerminalCertificateColoring (states i))
    (L C : Finset (Finset (Fin 13))) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsizeL : ∀ a ∈ L, 2 ≤ a.card)
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    CoverProperColoring L := by
  obtain ⟨i, e, hrep⟩ :=
    exists_represented_large_family_of_highclique_enumeration_concrete
      states T hstep hanchors L C hC hsub hlinL hsize hcost hsupport hT12 hlinC hpairC
  have hsupstate : ((states i).biUnion id).card = T := by
    rw [hrep, E19TerminalColoringBridge.card_support_image_perm, hsupport]
  exact coverProperColoring_of_enumerated_terminal_certificate
    states L (L.filter fun b => 3 ≤ b.card) i e hrep rfl hsizeL hlinL (hterm i hsupstate)

#print axioms E19HighcliqueProofcertInterface.coverProperColoring_of_highclique_proofcert

end E19HighcliqueProofcertInterface
