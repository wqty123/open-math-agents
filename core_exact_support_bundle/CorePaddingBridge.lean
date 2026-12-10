import E19m.IncidencePBDFull
import E19m.PaddingClassificationForward

/-!
Bridge between geometric six-block incidence data and the list/mask padding tables.
-/

namespace E19CorePaddingBridge

open E19IncidencePBD E19PaddingClassify

/-- Under an exact incidence-type match, the number of incident exact-cover types of block `i`
is exactly the tabulated degree `deg` used by the padding classifier. -/
theorem incidentTypes_card_eq_deg_of_incTypes_eq
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ) (i : Fin 6)
    (hty : ty < 10)
    (h : incTypes A = designFinset ty) :
    (incidentTypes A i).card = deg (designOf ty) i.val := by
  interval_cases ty <;> fin_cases i <;> unfold incidentTypes <;> rw [h] <;> decide

#print axioms E19CorePaddingBridge.incidentTypes_card_eq_deg_of_incTypes_eq


/-- Block size in the tabulated `deg + private padding` form. -/
theorem block_card_eq_deg_add_private_of_incTypes_eq
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ) (i : Fin 6)
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hty : ty < 10)
    (h : incTypes A = designFinset ty) :
    (A i).card = deg (designOf ty) i.val + (privateVertices A i).card := by
  rw [block_card_eq_incidentTypes_add_private A hlin i]
  rw [incidentTypes_card_eq_deg_of_incTypes_eq A ty i hty h]

#print axioms E19CorePaddingBridge.block_card_eq_deg_add_private_of_incTypes_eq


theorem designFinset_card_eq_design_length (ty : ℕ) (hty : ty < 10) :
    (designFinset ty).card = (designOf ty).length := by
  interval_cases ty <;> decide

/-- Core support in the tabulated `design length + private padding sum` form. -/
theorem support6_card_eq_design_length_add_sum_private_of_incTypes_eq
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ)
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hty : ty < 10)
    (h : incTypes A = designFinset ty) :
    (support6 A).card =
      (designOf ty).length + ∑ i : Fin 6, (privateVertices A i).card := by
  rw [support_card_eq_incTypes_add_sum_private A hlin]
  rw [h, designFinset_card_eq_design_length ty hty]

#print axioms E19CorePaddingBridge.support6_card_eq_design_length_add_sum_private_of_incTypes_eq


def degList (ty : ℕ) : List ℕ :=
  List.ofFn fun i : Fin 6 => deg (designOf ty) i.val

def privatePad (A : Fin 6 → Finset (Fin 13)) : List ℕ :=
  List.ofFn fun i : Fin 6 => (privateVertices A i).card

theorem cost_ofFn_eq_sum (f g : Fin 6 → ℕ) :
    cost (List.ofFn f) (List.ofFn g) = ∑ i : Fin 6, choose2m1 (f i + g i) := by
  simp [cost, Fin.sum_univ_six]
  omega

/-- The padding-table cost of a geometric six-block family is exactly its excess-cost sum. -/
theorem cost_privatePad_eq_sum_block_excess
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ)
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hty : ty < 10)
    (h : incTypes A = designFinset ty) :
    cost (degList ty) (privatePad A) =
      ∑ i : Fin 6, ((A i).card.choose 2 - 1) := by
  rw [degList, privatePad, cost_ofFn_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [choose2m1_eq_choose_two_sub_one]
  rw [block_card_eq_deg_add_private_of_incTypes_eq A ty i hlin hty h]

#print axioms E19CorePaddingBridge.cost_privatePad_eq_sum_block_excess


theorem privatePad_sum_eq_sum (A : Fin 6 → Finset (Fin 13)) :
    (privatePad A).sum = ∑ i : Fin 6, (privateVertices A i).card := by
  simp [privatePad, Fin.sum_univ_six]
  omega

/-- Support exactly in the viability-checker form `design.length + pad.sum`. -/
theorem support6_card_eq_viable_support_of_incTypes_eq
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ)
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hty : ty < 10)
    (h : incTypes A = designFinset ty) :
    (support6 A).card = (designOf ty).length + (privatePad A).sum := by
  rw [privatePad_sum_eq_sum]
  exact support6_card_eq_design_length_add_sum_private_of_incTypes_eq A ty hlin hty h

#print axioms E19CorePaddingBridge.support6_card_eq_viable_support_of_incTypes_eq


/-- The private-padding vector always satisfies the block-size bounds when all six primal
blocks have size between three and five. -/
theorem validBounds_privatePad_true
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ)
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hty : ty < 10)
    (h : incTypes A = designFinset ty)
    (hsize : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5) :
    validBounds (degList ty) (privatePad A) = true := by
  have hall : ∀ i : Fin 6,
      3 ≤ (privateVertices A i).card + deg (designOf ty) i.val ∧
      deg (designOf ty) i.val + (privateVertices A i).card ≤ 5 := by
    intro i
    have hbi := block_card_eq_deg_add_private_of_incTypes_eq A ty i hlin hty h
    have hs := hsize i
    omega
  simp [validBounds, degList, privatePad]
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  have h3 := hall 3
  have h4 := hall 4
  have h5 := hall 5
  exact ⟨⟨h0.1, h0.2⟩, ⟨h1.1, h1.2⟩, ⟨h2.1, h2.2⟩, ⟨h3.1, h3.2⟩,
    ⟨h4.1, h4.2⟩, ⟨h5.1, h5.2⟩⟩

#print axioms E19CorePaddingBridge.validBounds_privatePad_true


/-- Packaged viability of the geometric private-padding vector.  The lower reachability input is
exactly the half-cost support-gain inequality used by the exact-support enumeration. -/
theorem viable_privatePad_true
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ)
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hty : ty < 10)
    (h : incTypes A = designFinset ty)
    (hsize : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5)
    (hcost : ∑ i : Fin 6, ((A i).card.choose 2 - 1) ≤ 23)
    (hsup : (support6 A).card ≤ 13)
    (hreach : 12 ≤ (support6 A).card +
      3 * ((23 - ∑ i : Fin 6, ((A i).card.choose 2 - 1)) / 2)) :
    viable (designOf ty) (degList ty) (privatePad A) = true := by
  have hcosteq := cost_privatePad_eq_sum_block_excess A ty hlin hty h
  have hsupporteq := support6_card_eq_viable_support_of_incTypes_eq A ty hlin hty h
  have hvalid := validBounds_privatePad_true A ty hlin hty h hsize
  unfold viable
  rw [hvalid]
  rw [← hcosteq] at hcost hreach
  rw [hsupporteq] at hsup hreach
  simp [hcost, hsup, hreach]

#print axioms E19CorePaddingBridge.viable_privatePad_true


/-- Semantic form of the finite padding generator bounds for the geometric private-padding
vector.  This is the hypothesis needed by the padding classification's membership reflection. -/
theorem privatePad_bounds_semantic
    (A : Fin 6 → Finset (Fin 13)) (ty : ℕ)
    (hlin : ∀ i j : Fin 6, i ≠ j → (A i ∩ A j).card ≤ 1)
    (hty : ty < 10)
    (h : incTypes A = designFinset ty)
    (hsize : ∀ i : Fin 6, 3 ≤ (A i).card ∧ (A i).card ≤ 5) :
    ∀ z ∈ (degList ty).zip (privatePad A),
      (3 - z.1) ≤ z.2 ∧ z.1 + z.2 ≤ 5 := by
  have hbound : ∀ i : Fin 6,
      (3 - deg (designOf ty) i.val) ≤ (privateVertices A i).card ∧
      deg (designOf ty) i.val + (privateVertices A i).card ≤ 5 := by
    intro i
    have hbi := block_card_eq_deg_add_private_of_incTypes_eq A ty i hlin hty h
    have hs := hsize i
    omega
  intro z hz
  simp [degList, privatePad] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbound 0
  · exact hbound 1
  · exact hbound 2
  · exact hbound 3
  · exact hbound 4
  · exact hbound 5

#print axioms E19CorePaddingBridge.privatePad_bounds_semantic

end E19CorePaddingBridge
