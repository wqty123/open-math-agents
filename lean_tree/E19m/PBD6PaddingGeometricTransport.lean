import E19m.PBD6PaddingPositiveInversion
import E19m.CorePaddingBridge
import E19m.PBD6PaddingViability

/-!
Geometric leaf-fact interface to census→padding→vertex transport.
The only geometric inputs are block sizes, excess cost, support reachability, and the
existence/linearity of representative geometries.  All finite census, padding orbit,
direction conversion, and vertex-population transport steps are closed here.
-/

namespace E19PBD6PaddingGeometricTransport

open Finset E19IncidencePBD E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6ExactCensus
open E19PBD6IncidenceBridge E19PBD6TransportRelabel E19PBD6CensusTransport
open E19PaddingClassify E19PaddingForwardTransport E19PBD6PaddingTypeBridge
open E19PBD6PaddingPositiveInversion E19CorePaddingBridge E19PBD6PaddingViability

theorem canonical_zip_bounds_of_geometry
    (inp : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) (ty : ℕ)
    (hty : ty < 10)
    (hinc : incTypes (fun j => inp (e.symm j)) = designFinset ty)
    (hlin : ∀ i j : Fin 6, i ≠ j →
      (((fun j => inp (e.symm j)) i) ∩ ((fun j => inp (e.symm j)) j)).card ≤ 1)
    (hsize : ∀ i : Fin 6,
      3 ≤ (inp (e.symm i)).card ∧ (inp (e.symm i)).card ≤ 5) :
    ∀ z ∈ ((List.range 6).map (deg (designOf ty))).zip (canonicalPrivateList inp e),
      (3 - z.1) ≤ z.2 ∧ z.1 + z.2 ≤ 5 := by
  let A : Fin 6 → Finset (Fin 13) := fun j => inp (e.symm j)
  have hpadEq : privatePad A = canonicalPrivateList inp e := by
    simpa [A] using privatePad_reindex_eq_canonicalPrivateList inp e
  intro z hz
  rw [← hpadEq] at hz
  change z ∈ (degList ty).zip (privatePad A) at hz
  change z ∈ List.ofFn (fun i : Fin 6 =>
    (deg (designOf ty) i.val, (privateVertices A i).card)) at hz
  rw [List.mem_ofFn] at hz
  obtain ⟨i, rfl⟩ := hz
  have hblock := block_card_eq_deg_add_private_of_incTypes_eq A ty i hlin hty hinc
  have hs : 3 ≤ (A i).card ∧ (A i).card ≤ 5 := by
    simpa [A] using hsize i
  omega

theorem canonical_inputs_of_geometry
    (inp : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) (ty : ℕ)
    (hty : ty < 10)
    (hinc : incTypes (fun j => inp (e.symm j)) = designFinset ty)
    (hlin : ∀ i j : Fin 6, i ≠ j →
      (((fun j => inp (e.symm j)) i) ∩ ((fun j => inp (e.symm j)) j)).card ≤ 1)
    (hsize : ∀ i : Fin 6,
      3 ≤ (inp (e.symm i)).card ∧ (inp (e.symm i)).card ≤ 5)
    (hcost : ∑ i : Fin 6, ((inp (e.symm i)).card.choose 2 - 1) ≤ 23)
    (hreach : 12 ≤ (support6 inp).card +
      3 * ((23 - ∑ i : Fin 6, ((inp i).card.choose 2 - 1)) / 2)) :
    (∀ z ∈ ((List.range 6).map (deg (designOf ty))).zip (canonicalPrivateList inp e),
      (3 - z.1) ≤ z.2 ∧ z.1 + z.2 ≤ 5) ∧
    viable (designOf ty) ((List.range 6).map (deg (designOf ty)))
      (canonicalPrivateList inp e) = true := by
  let A : Fin 6 → Finset (Fin 13) := fun j => inp (e.symm j)
  have hpadEq : privatePad A = canonicalPrivateList inp e := by
    simpa [A] using privatePad_reindex_eq_canonicalPrivateList inp e
  have hbounds := canonical_zip_bounds_of_geometry inp e ty hty hinc hlin hsize
  have hsizeA : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5 := by
    intro i
    simpa [A] using hsize i
  have hcostA : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23 := by
    change ∑ i : Fin 6, ((inp (e.symm i)).card.choose 2 - 1) ≤ 23
    exact hcost
  have hsupA : (support6 A).card ≤ 13 := Finset.card_le_univ (support6 A)
  have hcostre : (∑ i : Fin 6, ((inp (e.symm i)).card.choose 2 - 1)) =
      ∑ i : Fin 6, ((inp i).card.choose 2 - 1) := by
    exact Equiv.sum_comp e.symm (fun i => ((inp i).card.choose 2 - 1))
  have hsupre : support6 A = support6 inp := by
    simpa [A] using support6_reindex inp e
  have hreachA : 12 ≤ (support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2) := by
    rw [hsupre]
    change 12 ≤ (support6 inp).card +
      3 * ((23 - ∑ i : Fin 6, ((inp (e.symm i)).card.choose 2 - 1)) / 2)
    rw [hcostre]
    exact hreach
  have hv0 := viable_privatePad_true A ty hlin hty hinc hsizeA hcostA hsupA hreachA
  refine ⟨hbounds, ?_⟩
  rw [← hpadEq]
  change viable (designOf ty) (degList ty) (privatePad A) = true
  exact hv0

/-- Fully geometric census→padding→transport endpoint. -/
theorem census_transport_with_geometric_padding {ι : Type*}
    (inp : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).Nonempty)
    (hsize : ∀ i : Fin 6, 3 ≤ (inp i).card ∧ (inp i).card ≤ 5)
    (hcost : ∑ i : Fin 6, ((inp i).card.choose 2 - 1) ≤ 23)
    (hreach : 12 ≤ (support6 inp).card +
      3 * ((23 - ∑ i : Fin 6, ((inp i).card.choose 2 - 1)) / 2))
    (repOf : ι → Fin 6 → Finset (Fin 13))
    (hrepLin : ∀ r : ι, ∀ i j : Fin 6, i ≠ j →
      ((repOf r i) ∩ (repOf r j)).card ≤ 1)
    (hrepData : ∀ ty : ℕ, ty < 10 → ∀ rep : List ℕ, rep ∈ repsOf ty →
      ∃ r : ι,
        incTypes (repOf r) = designFinset ty ∧
        (fun j => (privateVertices (repOf r) j).card) = vecOfList rep) :
    ∃ ni : Fin nodes.length, ∃ r : ι, ∃ e ρ : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      states ni = img e (incTypes inp) ∧ ni.val ∈ exactIndices ∧
        ∀ i : Fin 6, ((repOf r) (ρ i)).map σ.toEmbedding = inp i := by
  apply census_transport_with_classified_padding inp hlin hpair repOf hrepLin
    (fun ty hty rep hrepin => hrepData ty hty rep hrepin)
  intro ni e hcensus hexact ty hty hni
  have hstateTy : states ni = designFinset ty :=
    state_eq_padding_designFinset_of_exact_type ni ty hty hni
  have hincCanon : incTypes (fun j => inp (e.symm j)) = designFinset ty := by
    calc
      incTypes (fun j => inp (e.symm j)) =
          (incTypes inp).image (fun q => q.map e.toEmbedding) := incTypes_reindex inp e
      _ = states ni := hcensus.symm
      _ = designFinset ty := hstateTy
  have hlinCanon : ∀ i j : Fin 6, i ≠ j →
      (((fun j => inp (e.symm j)) i) ∩ ((fun j => inp (e.symm j)) j)).card ≤ 1 := by
    intro i j hij
    exact hlin (e.symm i) (e.symm j) (fun h => hij (e.symm.injective h))
  have hsizeCanon : ∀ i : Fin 6,
      3 ≤ (inp (e.symm i)).card ∧ (inp (e.symm i)).card ≤ 5 := by
    intro i
    exact hsize (e.symm i)
  have hcostCanon : ∑ i : Fin 6, ((inp (e.symm i)).card.choose 2 - 1) ≤ 23 := by
    rw [Equiv.sum_comp e.symm (fun i => ((inp i).card.choose 2 - 1))]
    exact hcost
  exact canonical_inputs_of_geometry inp e ty hty hincCanon hlinCanon hsizeCanon hcostCanon hreach

#print axioms census_transport_with_geometric_padding

end E19PBD6PaddingGeometricTransport
