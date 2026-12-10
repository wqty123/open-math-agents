import E19m.PBD6DesignBridge
import E19m.CoreExactSupport

/-!
Direct highclique-cover interface for the completed fifteen-core census/transport theorem.
Unlike the earlier census-input version, this theorem does not require the caller to know the
PBD type `ty`: the kernelized census supplies it.
-/

namespace E19HighcliqueCensusTransport

open E19CliqueExtraction
open E19PBD6DesignBridge
open E19CliqueCoreRepresentatives

theorem exists_enumSix_highclique_core_transport
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ ci : Fin 15, ∃ etot : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      ∀ j : Fin 6,
        (coreCanonicalBlocks ci j).map σ.toEmbedding =
          enumSix C hC (etot.symm j) := by
  let A := enumSix C hC
  have hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1 := by
    dsimp [A]
    exact enumSix_linear C hC hlinC
  have hpairA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).Nonempty := by
    dsimp [A]
    exact enumSix_pairwise_nonempty C hC hpairC
  have hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5 := by
    intro i
    have hmem : A i ∈ L.filter (fun b => 3 ≤ b.card) := by
      dsimp [A]
      exact hsub (enumSix_mem C hC i)
    exact hsize (A i) hmem
  have hreachT := E19CoreExactSupport.enumSix_support_reaches_target
    L C T hC hsub hsize hcost hsupport
  have hreach2 : T ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
    change T ≤ (((Finset.univ : Finset (Fin 6)).biUnion fun i => enumSix C hC i).card) +
      3 * ((23 - ∑ i : Fin 6, ((enumSix C hC i).card.choose 2 - 1)) / 2)
    exact hreachT
  have hreachA : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
    omega
  have hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23 := by
    have hsum : ∑ i : Fin 6, ((A i).card.choose 2 - 1) =
        ∑ a ∈ C, (a.card.choose 2 - 1) := by
      dsimp [A]
      exact sum_enumSix_eq_sum C hC fun a => a.card.choose 2 - 1
    rw [hsum]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
      hcost
  have hsupA : (E19IncidencePBD.support6 A).card ≤ 13 := Finset.card_le_univ _
  exact exists_highclique_core_transport_of_census A
    hlinA hpairA hsizeA hcostA hsupA hreachA

end E19HighcliqueCensusTransport
