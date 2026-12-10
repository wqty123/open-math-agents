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

end E19CorePaddingBridge
