import E19m.PBD6CensusTransport
import E19m.PBD6PaddingTypeBridge

/-!
Concrete positive-inversion adapter for the corrected forward padding classification.

This theorem isolates the remaining input-specific facts in `hpadInputs`: canonical private
counts must satisfy the table bounds and cost/support viability.  Once those are available,
the kernel-checked finite classification supplies the automorphism representative, and the
census/vertex-transport chain is closed here.
-/

namespace E19PBD6PaddingPositiveInversion

open Finset E19IncidencePBD E19PBD6Data E19PBD6Sat E19PBD6Census E19PBD6ExactCensus
open E19PBD6IncidenceBridge E19PBD6TransportRelabel E19PBD6CensusTransport
open E19PaddingClassify E19PaddingForwardTransport E19PBD6PaddingTypeBridge

def canonicalPrivateList (inp : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) : List ℕ :=
  [(privateVertices inp (e.symm (0 : Fin 6))).card,
   (privateVertices inp (e.symm (1 : Fin 6))).card,
   (privateVertices inp (e.symm (2 : Fin 6))).card,
   (privateVertices inp (e.symm (3 : Fin 6))).card,
   (privateVertices inp (e.symm (4 : Fin 6))).card,
   (privateVertices inp (e.symm (5 : Fin 6))).card]

theorem vecOfList_canonicalPrivateList (inp : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) :
    vecOfList (canonicalPrivateList inp e) =
      padPullback (fun i => (privateVertices inp i).card) e.symm := by
  funext j
  fin_cases j <;> rfl

/-- Census + forward padding classification + representative geometry ⇒ exact vertex transport.
`hpadInputs` is deliberately the only remaining leaf-dependent arithmetic input. -/
theorem census_transport_with_classified_padding {ι : Type*}
    (inp : Fin 6 → Finset (Fin 13))
    (hlin : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).card ≤ 1)
    (hpair : ∀ i j : Fin 6, i ≠ j → (inp i ∩ inp j).Nonempty)
    (repOf : ι → Fin 6 → Finset (Fin 13))
    (hrepLin : ∀ r : ι, ∀ i j : Fin 6, i ≠ j →
      ((repOf r i) ∩ (repOf r j)).card ≤ 1)
    (hrepData : ∀ ty : ℕ, ty < 10 → ∀ rep : List ℕ, rep ∈ repsOf ty →
      ∃ r : ι,
        incTypes (repOf r) = designFinset ty ∧
        (fun j => (privateVertices (repOf r) j).card) = vecOfList rep)
    (hpadInputs : ∀ (ni : Fin nodes.length) (e : Fin 6 ≃ Fin 6),
      states ni = img e (incTypes inp) → ni.val ∈ exactIndices →
      ∀ ty : ℕ, ty < 10 → exactIndices.getD ty 0 = ni.val →
        (∀ z ∈ ((List.range 6).map (deg (designOf ty))).zip (canonicalPrivateList inp e),
          (3 - z.1) ≤ z.2 ∧ z.1 + z.2 ≤ 5) ∧
        viable (designOf ty) ((List.range 6).map (deg (designOf ty)))
          (canonicalPrivateList inp e) = true) :
    ∃ ni : Fin nodes.length, ∃ r : ι, ∃ e ρ : Fin 6 ≃ Fin 6, ∃ σ : Fin 13 ≃ Fin 13,
      states ni = img e (incTypes inp) ∧ ni.val ∈ exactIndices ∧
        ∀ i : Fin 6, ((repOf r) (ρ i)).map σ.toEmbedding = inp i := by
  classical
  obtain ⟨ni, e, hcensus, hexact⟩ := incidence_types_census inp hlin hpair
  obtain ⟨ty, hty, hni⟩ := exists_type_of_exact_node hexact
  have hstateTy : states ni = designFinset ty :=
    state_eq_padding_designFinset_of_exact_type ni ty hty hni
  let pad := canonicalPrivateList inp e
  obtain ⟨hbounds, hviable⟩ := hpadInputs ni e hcensus hexact ty hty hni
  obtain ⟨a, repList, hautoDesign, hpadvec, hrepin⟩ :=
    exists_padding_witness_transport_data ty pad hty (by rfl) hbounds hviable
  obtain ⟨r, htypesrep, hrepPad⟩ := hrepData ty hty repList hrepin
  let ρ : Fin 6 ≃ Fin 6 := e.trans a
  have hcomp : img ρ (incTypes inp) = incTypes (repOf r) := by
    calc
      img ρ (incTypes inp) = img a (img e (incTypes inp)) := by
        exact img_trans e a (incTypes inp)
      _ = img a (states ni) := by rw [← hcensus]
      _ = img a (designFinset ty) := by rw [hstateTy]
      _ = designFinset ty := hautoDesign
      _ = incTypes (repOf r) := htypesrep.symm
  have hdesign : incTypes (repOf r) =
      (incTypes inp).image (Finset.map ρ.toEmbedding) := hcomp.symm
  have hcanonical : padPullback (fun i => (privateVertices inp i).card) e.symm =
      vecOfList pad := (vecOfList_canonicalPrivateList inp e).symm
  have horbit : padPullback (vecOfList pad) a.symm =
      fun j => (privateVertices (repOf r) j).card := by
    rw [← hrepPad] at hpadvec
    exact hpadvec
  have hpad : padPullback (fun i => (privateVertices inp i).card) ρ.symm =
      fun j => (privateVertices (repOf r) j).card := by
    exact pullback_padding_of_forward_automorphism_witness e a ρ rfl
      (fun i => (privateVertices inp i).card)
      (vecOfList pad)
      (fun j => (privateVertices (repOf r) j).card)
      hcanonical horbit
  obtain ⟨σ, hσ⟩ := exists_perm_transport_blocks_input_indexed_of_pullback
    (repOf r) inp (hrepLin r) hlin ρ hdesign hpad
  exact ⟨ni, r, e, ρ, σ, hcensus, hexact, hσ⟩

#print axioms census_transport_with_classified_padding

end E19PBD6PaddingPositiveInversion
