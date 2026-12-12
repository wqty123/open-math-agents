import E19m.HighcliqueCensusTransport
import E19m.AnchoredReachability
import E19m.TerminalColoringBridge
import E19m.HighcliqueLegality

/-!
Semantic skeleton for the highclique anchored enumeration.

If an enumeration contains every anchored representative core and is saturated under every
legal one-block extension, then every concrete highclique large-block family is represented,
up to a vertex permutation, by one enumerated state.  The remaining certificate work is to
implement such a `states` function and prove `legalStepProp` for the exact legality predicate.
-/

namespace E19HighcliqueReachabilitySkeleton

open E19CliqueExtraction
open E19HighcliqueCensusTransport
open E19TerminalColoringBridge

theorem exists_represented_large_family_of_highclique_enumeration
    {ι : Type*} (states : ι → Finset (Finset (Fin 13)))
    (Legal : Finset (Finset (Fin 13)) → Finset (Fin 13) → Prop)
    (hstep : AnchoredInduction.legalStepProp states Legal)
    (hanchors : ∀ ci : Fin 15, ∃ i0 : ι,
      states i0 = coreCanonicalFamily ci)
    (L C : Finset (Finset (Fin 13))) (T : ℕ) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (hlegal : ∀ W : Finset (Finset (Fin 13)),
      W ⊆ L.filter (fun b => 3 ≤ b.card) →
      ∀ B ∈ (L.filter fun b => 3 ≤ b.card) \ C, B ∉ W → Legal W B) :
    ∃ i : ι, ∃ e : Fin 13 ≃ Fin 13,
      states i = (L.filter fun b => 3 ≤ b.card).image (Finset.map e.toEmbedding) := by
  obtain ⟨ci, etot, σ, htrans⟩ := exists_enumSix_highclique_core_transport
    L C T hC hsub hsize hcost hsupport hT12 hlinC hpairC
  obtain ⟨i0, hstate0⟩ := hanchors ci
  have hfam := image_coreCanonicalFamily_eq_clique C hC ci etot σ htrans
  have hback : C.image (Finset.map σ.symm.toEmbedding) = coreCanonicalFamily ci := by
    have hdouble := image_map_symm_left (coreCanonicalFamily ci) σ
    rw [hfam] at hdouble
    exact hdouble
  have hinit : states i0 = C.image (Finset.map σ.symm.toEmbedding) := by
    exact hstate0.trans hback.symm
  exact AnchoredInduction.reach_large_family states Legal hstep
    (L.filter fun b => 3 ≤ b.card) C i0 σ.symm hinit hsub hlegal

open E19HighcliqueLegality

/-- Concrete version using the actual cost/support/linearity legality predicate.  Unlike the
generic skeleton, no separate `hlegal` hypothesis is needed: exact-support reachability proves
that every remaining large block is legal at every prefix. -/
theorem exists_represented_large_family_of_highclique_enumeration_concrete
    {ι : Type*} (states : ι → Finset (Finset (Fin 13))) (T : ℕ)
    (hstep : AnchoredInduction.legalStepProp states (LegalHighclique T))
    (hanchors : ∀ ci : Fin 15, ∃ i0 : ι,
      states i0 = coreCanonicalFamily ci)
    (L C : Finset (Finset (Fin 13))) (hC : C.card = 6)
    (hsub : C ⊆ L.filter (fun b => 3 ≤ b.card))
    (hlinL : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hcost : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) ≤ 23)
    (hsupport : ((L.filter (fun b => 3 ≤ b.card)).biUnion id).card = T)
    (hT12 : 12 ≤ T)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∃ i : ι, ∃ e : Fin 13 ≃ Fin 13,
      states i = (L.filter fun b => 3 ≤ b.card).image (Finset.map e.toEmbedding) := by
  have hlinH : ∀ a ∈ L.filter (fun b => 3 ≤ b.card),
      ∀ b ∈ L.filter (fun b => 3 ≤ b.card), a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    exact hlinL a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hlegal : ∀ W : Finset (Finset (Fin 13)),
      W ⊆ L.filter (fun b => 3 ≤ b.card) →
      ∀ B ∈ (L.filter fun b => 3 ≤ b.card) \ C, B ∉ W →
        LegalHighclique T W B := by
    intro W hW B hB hBW
    have hBH : B ∈ L.filter (fun b => 3 ≤ b.card) := (Finset.mem_sdiff.mp hB).1
    exact legalHighclique_of_large_prefix
      (L.filter fun b => 3 ≤ b.card) T hsize hcost hsupport hlinH W hW B hBH hBW
  exact exists_represented_large_family_of_highclique_enumeration
    states (LegalHighclique T) hstep hanchors L C T hC hsub hsize hcost hsupport hT12
    hlinC hpairC hlegal

end E19HighcliqueReachabilitySkeleton
