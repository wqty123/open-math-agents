import E19m.PBD6PaddingPositiveInversion
import E19m.CorePaddingBridge

/-!
Geometric justification of the padding classifier's local bounds and viability predicate.
This is the exact arithmetic input needed by `census_transport_with_classified_padding`.
-/

namespace E19PBD6PaddingViability

open Finset E19IncidencePBD E19PaddingClassify E19PaddingForwardTransport
open E19PBD6PaddingPositiveInversion E19CorePaddingBridge

theorem validBounds_ofFn_of_pointwise (f g : Fin 6 → ℕ)
    (h : ∀ i : Fin 6, (3 - f i) ≤ g i ∧ f i + g i ≤ 5) :
    validBounds (List.ofFn f) (List.ofFn g) = true := by
  unfold validBounds
  rw [List.all_eq_true]
  intro z hz
  change z ∈ List.ofFn (fun i => (f i, g i)) at hz
  rw [List.mem_ofFn] at hz
  obtain ⟨i, rfl⟩ := hz
  simp [h i]

theorem privatePad_reindex_eq_canonicalPrivateList
    (inp : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) :
    privatePad (fun j => inp (e.symm j)) = canonicalPrivateList inp e := by
  simp [privatePad, canonicalPrivateList, privateVertices_reindex]

theorem canonical_validBounds_of_geometry
    (inp : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) (ty : ℕ)
    (hty : ty < 10)
    (hinc : incTypes (fun j => inp (e.symm j)) = designFinset ty)
    (hlin : ∀ i j : Fin 6, i ≠ j →
      (((fun j => inp (e.symm j)) i) ∩ ((fun j => inp (e.symm j)) j)).card ≤ 1)
    (hsize : ∀ i : Fin 6,
      3 ≤ (inp (e.symm i)).card ∧ (inp (e.symm i)).card ≤ 5) :
    validBounds ((List.range 6).map (deg (designOf ty))) (canonicalPrivateList inp e) = true := by
  let A : Fin 6 → Finset (Fin 13) := fun j => inp (e.symm j)
  have hpadEq : privatePad A = canonicalPrivateList inp e := by
    simpa [A] using privatePad_reindex_eq_canonicalPrivateList inp e
  rw [← hpadEq]
  change validBounds (degList ty) (privatePad A) = true
  apply validBounds_ofFn_of_pointwise
  intro i
  have hblock := block_card_eq_deg_add_private_of_incTypes_eq A ty i hlin hty hinc
  have hs : 3 ≤ (A i).card ∧ (A i).card ≤ 5 := by
    simpa [A] using hsize i
  change (A i).card = deg (designOf ty) i.val + (privateVertices A i).card at hblock
  omega

theorem canonical_viable_of_geometry
    (inp : Fin 6 → Finset (Fin 13)) (e : Fin 6 ≃ Fin 6) (ty : ℕ)
    (hty : ty < 10)
    (hinc : incTypes (fun j => inp (e.symm j)) = designFinset ty)
    (hlin : ∀ i j : Fin 6, i ≠ j →
      (((fun j => inp (e.symm j)) i) ∩ ((fun j => inp (e.symm j)) j)).card ≤ 1)
    (hsize : ∀ i : Fin 6,
      3 ≤ (inp (e.symm i)).card ∧ (inp (e.symm i)).card ≤ 5)
    (hcost : ∑ i : Fin 6, ((inp (e.symm i)).card.choose 2 - 1) ≤ 23)
    (hsupport12 : 12 ≤ (support6 inp).card) :
    viable (designOf ty) ((List.range 6).map (deg (designOf ty)))
      (canonicalPrivateList inp e) = true := by
  let A : Fin 6 → Finset (Fin 13) := fun j => inp (e.symm j)
  have hpadEq : privatePad A = canonicalPrivateList inp e := by
    simpa [A] using privatePad_reindex_eq_canonicalPrivateList inp e
  have hvb : validBounds ((List.range 6).map (deg (designOf ty)))
      (canonicalPrivateList inp e) = true :=
    canonical_validBounds_of_geometry inp e ty hty hinc hlin hsize
  have hcosteq0 := cost_privatePad_eq_sum_block_excess A ty hlin hty hinc
  have hcosteq : cost (degList ty) (privatePad A) ≤ 23 := by
    rw [hcosteq0]
    exact hcost
  have hsupporteq0 := support6_card_eq_viable_support_of_incTypes_eq A ty hlin hty hinc
  have hsup_reindex : support6 A = support6 inp := by
    simpa [A] using support6_reindex inp e
  have hsupport12A : 12 ≤ (support6 A).card := by
    rw [hsup_reindex]
    exact hsupport12
  have hsup13A : (support6 A).card ≤ 13 := by
    exact Finset.card_le_univ (support6 A)
  unfold viable
  rw [hvb]
  have hceq : cost ((List.range 6).map (deg (designOf ty))) (canonicalPrivateList inp e) =
      cost (degList ty) (privatePad A) := by
    rw [← hpadEq]
    rfl
  have hseq : (designOf ty).length + (canonicalPrivateList inp e).sum =
      (designOf ty).length + (privatePad A).sum := by
    rw [← hpadEq]
  rw [hceq, hseq]
  have hsupform : (designOf ty).length + (privatePad A).sum = (support6 A).card := by
    exact hsupporteq0.symm
  rw [hsupform]
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  exact ⟨trivial, ⟨hcosteq, hsup13A⟩, by omega⟩

#print axioms canonical_validBounds_of_geometry
#print axioms canonical_viable_of_geometry

end E19PBD6PaddingViability
