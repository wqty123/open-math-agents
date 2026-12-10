import E19m.AnchoredLegalityMonotonicity
import E19m.PermutationInvariance

/-!
Semantic obligations for one anchored saturation witness.

A witness permutation is sound when it fixes the anchored core as a finset.  Then applying it
to the whole core+extension state is the same as keeping the core fixed and transporting only
the extension blocks, exactly as the bitstream verifier does.
-/

namespace E19AnchoredWitnessSemantics

open E19AnchoredLegalityMonotonicity
open E19HighcliqueLegality
open E19SupportReachability

/-- The witness fixes the anchored core as an unordered family. -/
def CoreInvariant (core : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) : Prop :=
  core.image (Finset.map σ.toEmbedding) = core

/-- If a witness fixes the core, transporting core+extensions globally is exactly the
bitstream operation: keep the same core and transport only the extension masks. -/
theorem image_core_union_ext_of_coreInvariant
    (core ext : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13)
    (hcore : CoreInvariant core σ) :
    (core ∪ ext).image (Finset.map σ.toEmbedding) =
      core ∪ ext.image (Finset.map σ.toEmbedding) := by
  rw [Finset.image_union, hcore]

theorem excessCost_map_perm (A : Finset (Fin 13)) (σ : Fin 13 ≃ Fin 13) :
    excessCost (A.map σ.toEmbedding) = excessCost A := by
  dsimp [excessCost]
  rw [Finset.card_map]

theorem familyCost_image_perm
    (W : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) :
    familyCost (W.image (Finset.map σ.toEmbedding)) = familyCost W := by
  dsimp [familyCost]
  calc (∑ x ∈ W.image (Finset.map σ.toEmbedding), excessCost x)
      = ∑ x ∈ W, excessCost (x.map σ.toEmbedding) := by
        apply Finset.sum_image
        intro A hA B hB hEq
        exact (Finset.map_injective σ.toEmbedding) hEq
    _ = ∑ x ∈ W, excessCost x := by
        apply Finset.sum_congr rfl
        intro A hA
        exact excessCost_map_perm A σ

/-- Quick executable legality is invariant under the witness permutation.  This is the semantic
justification for checking saturation witnesses in transported coordinates. -/
theorem quickLegalHighclique_image_perm
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) (σ : Fin 13 ≃ Fin 13)
    (h : QuickLegalHighclique W B) :
    QuickLegalHighclique (W.image (Finset.map σ.toEmbedding)) (B.map σ.toEmbedding) := by
  obtain ⟨h3,h5,hlin,hcost⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rwa [Finset.card_map]
  · rwa [Finset.card_map]
  · intro U hU
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    have hcap := hlin V hV
    have himg : ((B.map σ.toEmbedding) ∩ (V.map σ.toEmbedding)).card = (B ∩ V).card := by
      rw [← Finset.map_inter]
      exact Finset.card_map _
    rw [himg]
    exact hcap
  · have himg : insert (B.map σ.toEmbedding) (W.image (Finset.map σ.toEmbedding)) =
        (insert B W).image (Finset.map σ.toEmbedding) := by
      rw [Finset.image_insert]
    rw [himg, familyCost_image_perm]
    exact hcost

#print axioms image_core_union_ext_of_coreInvariant
#print axioms quickLegalHighclique_image_perm

end E19AnchoredWitnessSemantics
