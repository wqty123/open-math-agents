import E19m.PBD6PaddingGeometricTransport
import E19m.CliqueCorePermutation

/-!
Concrete representative-geometry instantiation of the geometric census→padding
transport theorem using the fifteen extracted high-clique cores.

The core tables are untrusted finite witnesses only: every representative incidence
family, private-padding count, linearity fact, and coverage row used below is checked
semantically by Lean.
-/

namespace E19CliqueCoreRepresentatives

open Finset E19IncidencePBD E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6ExactCensus
open E19PBD6TransportRelabel E19PBD6CensusTransport E19PaddingClassify
open E19PaddingForwardTransport E19PBD6PaddingGeometricTransport

/-- Canonical-coordinate geometry of an extracted core.  `inputToCanonical` is the
position map of the tabulated canonical-order arrangement, so its inverse reindexes
input-labelled blocks into canonical labels. -/
def canonicalCoreBlocks (ci : Fin 15) (j : Fin 6) : Finset (Fin 13) :=
  coreBlocks ci ((inputToCanonical ci).symm j)

theorem canonicalCore_linear (ci : Fin 15) :
    ∀ i j : Fin 6, i ≠ j →
      ((canonicalCoreBlocks ci i) ∩ (canonicalCoreBlocks ci j)).card ≤ 1 := by
  fin_cases ci <;> decide

theorem canonicalCore_incTypes (ci : Fin 15) :
    E19IncidencePBD.incTypes (canonicalCoreBlocks ci) = E19PaddingClassify.designFinset (coreTy ci.1) := by
  fin_cases ci <;> decide

theorem canonicalCore_privateCounts (ci : Fin 15) :
    (fun j => (E19IncidencePBD.privateVertices (canonicalCoreBlocks ci) j).card) =
      vecOfList (coreRepPad ci.1) := by
  fin_cases ci <;> funext j <;> fin_cases j <;> decide

/-- Every viable padding representative row in the forward padding census is realized
by exactly one of the fifteen extracted cores, in canonical coordinates. -/
theorem core_rep_coverage (ty : ℕ) (hty : ty < 10) (rep : List ℕ)
    (hrep : rep ∈ E19PaddingClassify.repsOf ty) :
    ∃ ci : Fin 15, coreTy ci.1 = ty ∧ coreRepPad ci.1 = rep := by
  interval_cases ty <;> simp [E19PaddingClassify.repsOf] at hrep
  · subst rep
    exact ⟨⟨3, by decide⟩, rfl, rfl⟩
  · rcases hrep with rfl | rfl
    · exact ⟨⟨14, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨10, by decide⟩, rfl, rfl⟩
  · rcases hrep with rfl | rfl | rfl
    · exact ⟨⟨4, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨11, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨12, by decide⟩, rfl, rfl⟩
  · rcases hrep with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨9, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨8, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨7, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨6, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨5, by decide⟩, rfl, rfl⟩
  · subst rep
    exact ⟨⟨13, by decide⟩, rfl, rfl⟩

theorem core_rep_data (ty : ℕ) (hty : ty < 10) (rep : List ℕ)
    (hrep : rep ∈ E19PaddingClassify.repsOf ty) :
    ∃ ci : Fin 15,
      E19IncidencePBD.incTypes (canonicalCoreBlocks ci) = E19PaddingClassify.designFinset ty ∧
      (fun j => (E19IncidencePBD.privateVertices (canonicalCoreBlocks ci) j).card) = vecOfList rep := by
  obtain ⟨ci, htyci, hrepci⟩ := core_rep_coverage ty hty rep hrep
  refine ⟨ci, ?_, ?_⟩
  · simpa [htyci] using canonicalCore_incTypes ci
  · simpa [hrepci] using canonicalCore_privateCounts ci

/-- Concrete endpoint after instantiating representative geometry by the fifteen
canonicalized extracted high-clique cores.  The remaining assumptions are the actual
geometric leaf facts about the input six blocks. -/
theorem census_transport_with_canonical_core_padding
    (inp : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).Nonempty)
    (hsize : ∀ i : Fin 6, 3 ≤ (inp i).card ∧ (inp i).card ≤ 5)
    (hcost : ∑ i : Fin 6, ((inp i).card.choose 2 - 1) ≤ 23)
    (hreach : 12 ≤ (support6 inp).card +
      3 * ((23 - ∑ i : Fin 6, ((inp i).card.choose 2 - 1)) / 2)) :
    ∃ ni : Fin nodes.length, ∃ ci : Fin 15, ∃ e ρ : Fin 6 ≃ Fin 6,
      ∃ σ : Fin 13 ≃ Fin 13,
        states ni = img e (incTypes inp) ∧ ni.val ∈ exactIndices ∧
          ∀ i : Fin 6, ((canonicalCoreBlocks ci) (ρ i)).map σ.toEmbedding = inp i := by
  exact census_transport_with_geometric_padding inp hlin hpair hsize hcost hreach
    canonicalCoreBlocks canonicalCore_linear core_rep_data

#print axioms core_rep_coverage
#print axioms core_rep_data
#print axioms census_transport_with_canonical_core_padding

end E19CliqueCoreRepresentatives
