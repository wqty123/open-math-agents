import E19m.PBD6DesignBridge
import E19m.CoreExactSupport

/-!
Direct `enumSix` interface for high-clique representative transport.

This packages the ambient exact-cover cost/support bookkeeping needed by
`exists_highclique_core_transport_of_census`, so downstream proofcert glue only has to supply
the six-core extraction hypotheses.
-/

namespace E19EnumSixCoreTransport

open E19CliqueExtraction
open E19CliqueCoreRepresentatives

/-- Direct highclique classification of an extracted six-block core in an ambient linear exact
cover.  The output is a global vertex permutation transporting one of the fifteen anchored
representative cores onto the input core, up to the output block-coordinate equivalence. -/
theorem exists_highclique_core_transport_of_enumSix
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
  have hreachT := E19CoreExactSupport.enumSix_support_reaches_target
    L C T hC hsub hsize hcost hsupport
  have hreachA : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
    have hreach2 : T ≤ (E19IncidencePBD.support6 A).card +
        3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
      change T ≤ (((Finset.univ : Finset (Fin 6)).biUnion fun i => enumSix C hC i).card) +
        3 * ((23 - ∑ i : Fin 6, ((enumSix C hC i).card.choose 2 - 1)) / 2)
      exact hreachT
    omega
  exact E19PBD6DesignBridge.exists_highclique_core_transport_of_census
    A hlinA hpairA hsizeA hcostA hsupA hreachA

#print axioms exists_highclique_core_transport_of_enumSix

/-- Vertex permutation action on a family of vertex blocks. -/
def img13 (σ : Fin 13 ≃ Fin 13) (W : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  W.image (Finset.map σ.toEmbedding)

/-- The unordered root family of a representative core.  Ordering is irrelevant at the compact
endpoint, so this is the direct semantic object transported into the ambient large-block family. -/
def coreRootFamily (ci : Fin 15) : Finset (Finset (Fin 13)) :=
  (Finset.univ : Finset (Fin 6)).image (coreCanonicalBlocks ci)

/-- Compact-endpoint-shaped output of highclique classification: the transported unordered
representative root family is contained in the ambient family of large blocks.  This theorem keeps
only the semantic finsets and does not depend on any particular mask-list encoding. -/
theorem exists_highclique_root_family_transport_of_enumSix
    (H C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ H.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ H.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ H.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((H.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ ci : Fin 15, ∃ σ : Fin 13 ≃ Fin 13,
      img13 σ (coreRootFamily ci) ⊆ H.filter (fun b => 3 ≤ b.card) := by
  obtain ⟨ci, etot, σ, hσ⟩ := exists_highclique_core_transport_of_enumSix
    H C T hC hsub hsize hcost hsupport hT12 hlinC hpairC
  refine ⟨ci, σ, ?_⟩
  intro X hX
  rw [img13, Finset.mem_image] at hX
  obtain ⟨B, hB, rfl⟩ := hX
  rw [coreRootFamily, Finset.mem_image] at hB
  obtain ⟨j, -, rfl⟩ := hB
  rw [hσ j]
  exact hsub (enumSix_mem C hC (etot.symm j))

#print axioms exists_highclique_root_family_transport_of_enumSix

end E19EnumSixCoreTransport
