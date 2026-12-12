import BiglineCompletionInterface
import E19m.ValidFamCardBound
import Mathlib.Tactic

namespace E19DenseTargetExtraction

open SAT2023EFLInterface
open E19WeightedDegreeDeletion

theorem costof_eq_choose2_sub_one_of_valid_size {n : ℕ} (h3 : 3 ≤ n) (h5 : n ≤ 5) :
    E19Sat.costof n = n.choose 2 - 1 := by
  interval_cases n <;> decide

theorem biglineCost_eq_costF_of_validFam {H : Fam} (hH : ValidFam H) :
    biglineCost H = E19Sat.costF H := by
  unfold biglineCost E19Sat.costF
  apply Finset.sum_congr rfl
  intro u hu
  exact (costof_eq_choose2_sub_one_of_valid_size (hH.1 u hu).1 (hH.1 u hu).2).symm

/-- Exact terminal-target extraction theorem.  For a certified valid big-line state,
the only extra data needed for `DenseBiglineInput` are active cardinality at least 6
and support at least 12; all size, linearity, upper-cardinality and cost conditions are
already invariant consequences. -/
theorem denseBiglineInput_of_validFam_card_support {H : Fam}
    (hH : ValidFam H) (h6 : 6 ≤ H.card) (hsupport : 12 ≤ (H.biUnion id).card) :
    DenseBiglineInput H := by
  refine ⟨hH.1, hH.2.1, h6, card_le_11_of_validFam hH, hsupport, ?_⟩
  rw [biglineCost_eq_costF_of_validFam hH]
  exact hH.2.2

#print axioms biglineCost_eq_costF_of_validFam
#print axioms denseBiglineInput_of_validFam_card_support

end E19DenseTargetExtraction
