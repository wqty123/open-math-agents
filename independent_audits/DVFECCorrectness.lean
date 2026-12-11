import E19m.WeightedGoodIso
import E19m.ReferenceEdgeTransport

open Finset E19Atomic E19AtomicMask E19Sat

namespace E19DVFECCorrectness

abbrev Fam := Finset (Finset (Fin 13))

/-- Full mathematical reduction for weighted DVFEC.

If the byte-stream validator establishes the representative-level scan fact `hscan`,
then every valid family is represented up to isomorphism by a certified state.
No canonicalization correctness is assumed anywhere in this theorem. -/
theorem weighted_dvfec_reach {ι : Type*} (states : ι → Fam)
    (weight : ℕ → ℕ)
    (hscan : ∀ i B, E19WeightedDegreeDeletion.DegGoodW weight (states i) B →
      ∃ j π, states j = img π (insert B (states i)))
    {i0 : ι} {e0 : Fin 13 ≃ Fin 13}
    (hroot : states i0 = img e0 (∅ : Fam)) :
    ∀ H, E19WeightedDegreeDeletion.ValidFam H → ∃ i e, states i = img e H := by
  have hstep : ∀ i (e : Fin 13 ≃ Fin 13) W B,
      states i = img e W → E19WeightedDegreeDeletion.DegGoodW weight W B →
      ∃ j e', states j = img e' (insert B W) :=
    E19ReferenceEdgeTransport.hstep_of_forward_reference_edges states
      (E19WeightedDegreeDeletion.DegGoodW weight)
      (E19WeightedGoodIso.degGoodW_img weight) hscan
  exact E19WeightedDegreeDeletion.weighted_degree_maxdeletion_reach states weight hstep hroot

#print axioms weighted_dvfec_reach

end E19DVFECCorrectness
