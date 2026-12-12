import E19m.CoreExactSupport
import E19m.CliqueCoreCanonicalTransport

/-!
High-clique exact-support endpoint: global exact-cover cost/support leaf facts imply
that the indexed six-clique core is vertex-transport equivalent to one of the fifteen
canonical core representatives.
-/

namespace E19CliqueCoreRepresentatives

open Finset E19IncidencePBD E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6ExactCensus
open E19PaddingClassify E19CoreExactSupport E19CliqueExtraction

theorem clique_core_transport_of_exact_support
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcovercost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card),
      (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ ni : Fin nodes.length, ∃ ci : Fin 15, ∃ e ρ : Fin 6 ≃ Fin 6,
      ∃ σ : Fin 13 ≃ Fin 13,
        states ni = img e (incTypes (enumSix C hC)) ∧ ni.val ∈ exactIndices ∧
          ∀ i : Fin 6,
            ((canonicalCoreBlocks ci) (ρ i)).map σ.toEmbedding = enumSix C hC i := by
  let inp := enumSix C hC
  have hlin : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1 := by
    dsimp [inp]
    exact enumSix_linear C hC hlinC
  have hpair : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).Nonempty := by
    dsimp [inp]
    exact enumSix_pairwise_nonempty C hC hpairC
  have hsizeI : ∀ i : Fin 6, 3 ≤ (inp i).card ∧ (inp i).card ≤ 5 := by
    intro i
    have hmem : inp i ∈ L.filter (fun b => 3 ≤ b.card) := by
      dsimp [inp]
      exact hsub (enumSix_mem C hC i)
    exact hsize (inp i) hmem
  have hcostI : ∑ i : Fin 6, ((inp i).card.choose 2 - 1) ≤ 23 := by
    have hsum : ∑ i : Fin 6, ((inp i).card.choose 2 - 1) =
        ∑ a ∈ C, (a.card.choose 2 - 1) := by
      dsimp [inp]
      exact sum_enumSix_eq_sum C hC fun a => a.card.choose 2 - 1
    rw [hsum]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _)
      hcovercost
  have hreachT := enumSix_support_reaches_target L C T hC hsub hsize hcovercost hsupport
  have hreach : 12 ≤ (support6 inp).card +
      3 * ((23 - ∑ i : Fin 6, ((inp i).card.choose 2 - 1)) / 2) := by
    change 12 ≤ (((Finset.univ : Finset (Fin 6)).biUnion fun i => enumSix C hC i).card) +
      3 * ((23 - ∑ i : Fin 6, ((enumSix C hC i).card.choose 2 - 1)) / 2)
    omega
  simpa [inp] using census_transport_with_canonical_core_padding inp
    hlin hpair hsizeI hcostI hreach

#print axioms clique_core_transport_of_exact_support

end E19CliqueCoreRepresentatives
