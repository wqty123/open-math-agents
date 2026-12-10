import E19m.AnchoredWitnessSemantics
import E19m.TerminalColoringBridge

/-!
Permutation invariance of the full semantic highclique legality predicate.

This is needed because `legalStepProp` quantifies over arbitrary transported coordinates, while
the bitstream certificate checks saturation only in anchored representative coordinates.
-/

namespace E19HighcliqueLegalityPermutation

open E19HighcliqueLegality
open E19AnchoredWitnessSemantics
open E19SupportReachability

theorem familySupport_insert_image_perm
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) (σ : Fin 13 ≃ Fin 13) :
    ((insert (B.map σ.toEmbedding) (W.image (Finset.map σ.toEmbedding))).biUnion id).card =
      ((insert B W).biUnion id).card := by
  have himg : insert (B.map σ.toEmbedding) (W.image (Finset.map σ.toEmbedding)) =
      (insert B W).image (Finset.map σ.toEmbedding) := by
    rw [Finset.image_insert]
  rw [himg]
  exact E19TerminalColoringBridge.card_support_image_perm (insert B W) σ

/-- Full cost/support/linearity legality is invariant under vertex permutations. -/
theorem legalHighclique_image_perm
    (T : ℕ) (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) (σ : Fin 13 ≃ Fin 13)
    (h : LegalHighclique T W B) :
    LegalHighclique T (W.image (Finset.map σ.toEmbedding)) (B.map σ.toEmbedding) := by
  obtain ⟨h3,h5,hlin,hcost,hsup,hreach⟩ := h
  have himg : insert (B.map σ.toEmbedding) (W.image (Finset.map σ.toEmbedding)) =
      (insert B W).image (Finset.map σ.toEmbedding) := by
    rw [Finset.image_insert]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rwa [Finset.card_map]
  · rwa [Finset.card_map]
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    have hcap := hlin V hV
    have himgcap : ((B.map σ.toEmbedding) ∩ (V.map σ.toEmbedding)).card = (B ∩ V).card := by
      rw [← Finset.map_inter]
      exact Finset.card_map _
    rw [himgcap]
    exact hcap
  · rw [himg, familyCost_image_perm]
    exact hcost
  · change ((insert (B.map σ.toEmbedding) (W.image (Finset.map σ.toEmbedding))).biUnion id).card ≤ T
    rw [familySupport_insert_image_perm]
    exact hsup
  · change T ≤
      ((insert (B.map σ.toEmbedding) (W.image (Finset.map σ.toEmbedding))).biUnion id).card +
        3 * ((23 - familyCost (insert (B.map σ.toEmbedding) (W.image (Finset.map σ.toEmbedding)))) / 2)
    rw [familySupport_insert_image_perm, himg, familyCost_image_perm]
    exact hreach

#print axioms legalHighclique_image_perm

end E19HighcliqueLegalityPermutation
