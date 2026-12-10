import E19m.PBD6ExactCensus
import E19m.IncidencePBDFull

/-!
Bridge from six pairwise-intersecting linear primal blocks to the ten-class PBD6 census.
-/

open Finset E19IncidencePBD E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6Exact E19PBD6ExactCensus

namespace E19PBD6IncidenceBridge

theorem incTypes_pairComplete (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).Nonempty) :
    PairComplete (incTypes A) := by
  intro i j hij
  obtain ⟨q, hq, -⟩ := incTypes_exact_cover A hlin hpair hij
  exact ⟨q, hq.1, hq.2.1, hq.2.2⟩

/-- Final classification interface: the size-at-least-two incidence types of six
pairwise-intersecting linear blocks are S6-equivalent to one of the ten canonical PBD6
exact-cover nodes. -/
theorem incidence_types_census (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).Nonempty) :
    ∃ i : Fin nodes.length, ∃ e : Fin 6 ≃ Fin 6,
      states i = img e (incTypes A) ∧ i.val ∈ exactIndices := by
  apply exact_census
  · intro q hq
    exact (mem_incTypes.mp hq).1
  · intro q hq r hr hqr
    exact incTypes_inter_card_le_one A hlin hq hr hqr
  · exact incTypes_pairComplete A hlin hpair

#print axioms incidence_types_census

end E19PBD6IncidenceBridge
