import BiglineCompletionInterface
import E19m.ValidBlocksBitsReflection
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open SAT2023EFLInterface

namespace E19ValidBiglineCostReflection

/-- Cost of a valid-size line under the dense-H4 bigline convention. -/
theorem costof_eq_choose2_sub_one_of_valid_size {n : ℕ} (h3 : 3 ≤ n) (h5 : n ≤ 5) :
    E19Sat.costof n = n.choose 2 - 1 := by
  interval_cases n <;> decide

theorem biglineCost_eq_costF_of_size35 (B : Finset (Finset (Fin 13)))
    (hsize : ∀ b ∈ B, 3 ≤ b.card ∧ b.card ≤ 5) :
    biglineCost B = E19Sat.costF B := by
  unfold biglineCost E19Sat.costF
  apply Finset.sum_congr rfl
  intro u hu
  exact (costof_eq_choose2_sub_one_of_valid_size (hsize u hu).1 (hsize u hu).2).symm

/-- Standalone valid big-line predicate using the dense-H4 cost convention.
On `Fin 13` this is the exact semantic target of the encoded catalog-state checker. -/
def ValidBiglineCost (B : Finset (Finset (Fin 13))) : Prop :=
  (∀ b ∈ B, 3 ≤ b.card ∧ b.card ≤ 5) ∧
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (a ∩ b).card ≤ 1) ∧
  biglineCost B ≤ 23

theorem validBiglineCost_iff_validFam (B : Finset (Finset (Fin 13))) :
    ValidBiglineCost B ↔ E19WeightedDegreeDeletion.ValidFam B := by
  constructor
  · rintro ⟨hsize, hlin, hcost⟩
    refine ⟨hsize, hlin, ?_⟩
    rw [← biglineCost_eq_costF_of_size35 B hsize]
    exact hcost
  · rintro ⟨hsize, hlin, hcost⟩
    refine ⟨hsize, hlin, ?_⟩
    rw [biglineCost_eq_costF_of_size35 B hsize]
    exact hcost

/-- Executable catalog-state validation reflected onto the dense-H4 valid-bigline cost predicate. -/
theorem validBlocksBits_iff_validBiglineCost {bs : List ℕ}
    (hwf : wfBlocks bs = true) :
    E19ValidBlocksBitsReflection.validBlocksBits bs = true ↔
      ValidBiglineCost (bs.toFinset.image (decode 13)) := by
  rw [validBiglineCost_iff_validFam]
  exact E19ValidBlocksBitsReflection.validBlocksBits_iff_validFam hwf

#print axioms validBiglineCost_iff_validFam
#print axioms validBlocksBits_iff_validBiglineCost

end E19ValidBiglineCostReflection
