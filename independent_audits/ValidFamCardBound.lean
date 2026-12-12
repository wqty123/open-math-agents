import E19m.MaxDeletionWeighted
import Mathlib.Tactic

namespace E19WeightedDegreeDeletion

theorem costof_ge_two_of_valid_size {n : ℕ} (h3 : 3 ≤ n) (h5 : n ≤ 5) :
    2 ≤ E19Sat.costof n := by
  interval_cases n <;> decide

/-- Cost≤23 and minimum cost 2 per big line imply the global depth/cardinality bound K≤11.
This removes the scan depth limit as an extra logical assumption. -/
theorem card_le_11_of_validFam {H : Fam} (hH : ValidFam H) : H.card ≤ 11 := by
  have hterm : (∑ U ∈ H, 2) = 2 * H.card := by
    simp [Finset.sum_const, Nat.mul_comm]
  have hsum : 2 * H.card ≤ E19Sat.costF H := by
    unfold E19Sat.costF
    rw [← hterm]
    apply Finset.sum_le_sum
    intro u hu
    exact costof_ge_two_of_valid_size (hH.1 u hu).1 (hH.1 u hu).2
  have hc := hH.2.2
  omega

#print axioms card_le_11_of_validFam

end E19WeightedDegreeDeletion
