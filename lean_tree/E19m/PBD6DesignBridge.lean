import E19m.IndexedCoreTransport
import E19m.PBD6IncidenceBridge
import E19m.PBD6PaddingAlignment

/-!
Bridge from the kernelized PBD6 census to the type-indexed padding designs, and then to the
fifteen anchored high-clique representative cores.
-/

namespace E19PBD6DesignBridge

open E19PBD6Data E19PBD6Sat E19PBD6PaddingAlignment E19PBD6Census
open E19DesignAutomorphismTransport
open E19IndexedCoreTransport
open E19PBD6IncidenceBridge

theorem decode6_eq_maskToFinset (m : ℕ) :
    E19AtomicMask.decode 6 m = E19PaddingClassify.maskToFinset m := by
  ext x
  simp [E19AtomicMask.decode, E19PaddingClassify.maskToFinset, bit_eq_testBit]

theorem paddingDesignMasks_eq_designOf (ty : ℕ) (hty : ty < 10) :
    paddingDesignMasks ty = E19PaddingClassify.designOf ty := by
  interval_cases ty <;> rfl

theorem stateOf_paddingDesignMasks_eq_designFinset (ty : ℕ) (hty : ty < 10) :
    stateOf (paddingDesignMasks ty) = E19PaddingClassify.designFinset ty := by
  rw [paddingDesignMasks_eq_designOf ty hty]
  ext q
  simp [stateOf, E19PaddingClassify.designFinset, decode6_eq_maskToFinset]

theorem exists_ty_of_mem_exactIndices {x : ℕ} (hx : x ∈ exactIndices) :
    ∃ ty : ℕ, ty < 10 ∧ exactIndices.getD ty 0 = x := by
  simp [exactIndices] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0, by decide, rfl⟩
  · exact ⟨1, by decide, rfl⟩
  · exact ⟨2, by decide, rfl⟩
  · exact ⟨3, by decide, rfl⟩
  · exact ⟨4, by decide, rfl⟩
  · exact ⟨5, by decide, rfl⟩
  · exact ⟨6, by decide, rfl⟩
  · exact ⟨7, by decide, rfl⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨9, by decide, rfl⟩

theorem exists_reindexed_design_of_census
    (A : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).Nonempty) :
    ∃ ty : ℕ, ∃ e0 : Fin 6 ≃ Fin 6,
      ty < 10 ∧
      E19IncidencePBD.incTypes (fun j => A (e0.symm j)) =
        E19PaddingClassify.designFinset ty := by
  obtain ⟨i, e0, hstate, hiexact⟩ := incidence_types_census A hlin hpair
  obtain ⟨ty, hty, htyidx⟩ := exists_ty_of_mem_exactIndices hiexact
  have hrow := exact_row_eq_padding_design ty hty
  have hstate_row : states i = stateOf (paddingDesignMasks ty) := by
    unfold states
    rw [← htyidx]
    exact congrArg stateOf hrow
  have hstate_design : states i = E19PaddingClassify.designFinset ty :=
    hstate_row.trans (stateOf_paddingDesignMasks_eq_designFinset ty hty)
  have himg : E19PBD6Sat.img e0 (E19IncidencePBD.incTypes A) =
      E19PaddingClassify.designFinset ty := by
    exact hstate.symm.trans hstate_design
  refine ⟨ty, e0, hty, ?_⟩
  rw [E19IncidencePBD.incTypes_reindex]
  exact himg

/-- Complete high-level classification theorem: any pairwise-intersecting linear six-core
with the highclique cost/support reachability invariants is, after a coordinate relabeling,
the exact vertex-permutation image of one of the fifteen anchored representatives. -/
theorem exists_highclique_core_transport_of_census
    (A : Fin 6 → Finset (Fin 13))
    (hlinA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).card ≤ 1)
    (hpairA : ∀ i j : Fin 6, i ≠ j → ((A i) ∩ (A j)).Nonempty)
    (hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5)
    (hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23)
    (hsupA : (E19IncidencePBD.support6 A).card ≤ 13)
    (hreachA : 12 ≤ (E19IncidencePBD.support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2)) :
    ∃ ci : Fin 15, ∃ etot : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      ∀ j : Fin 6,
        (E19CliqueCoreRepresentatives.coreCanonicalBlocks ci j).map σ.toEmbedding =
          A (etot.symm j) := by
  obtain ⟨ty, e0, hty, hinc0⟩ := exists_reindexed_design_of_census A hlinA hpairA
  exact exists_core_transport_of_reindexed_census A e0 ty
    hlinA hsizeA hcostA hsupA hreachA hty hinc0

end E19PBD6DesignBridge
