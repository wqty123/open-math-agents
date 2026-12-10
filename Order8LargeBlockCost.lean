import Order8GeometricProfile

/-!
# Pair-cost exclusion of oversized order-eight core blocks

Actual pair-cost is quadratic in block size.  With eight core blocks of size at least three and
total pair-cost at most 23, no block can have size six or more.
-/

namespace E19Order8LargeBlockCost

open Finset

def actualPairCost (n : Nat) : Nat := n * (n - 1) / 2 - 1

theorem two_le_actualPairCost_of_three_le {n : Nat} (hn : 3 ≤ n) :
    2 ≤ actualPairCost n := by
  have hnm1 : 2 ≤ n - 1 := by omega
  have hprod : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul hn hnm1
  have hdiv : 3 ≤ n * (n - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact hprod
  unfold actualPairCost
  omega

theorem fourteen_le_actualPairCost_of_six_le {n : Nat} (hn : 6 ≤ n) :
    14 ≤ actualPairCost n := by
  have hnm1 : 5 ≤ n - 1 := by omega
  have hprod : 6 * 5 ≤ n * (n - 1) := Nat.mul_le_mul hn hnm1
  have hdiv : 15 ≤ n * (n - 1) / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 2)]
    exact hprod
  unfold actualPairCost
  omega

/-- Eight size-at-least-three blocks with total actual pair-cost at most 23 all have size at
most five.  A size-six block would already force total cost at least `14+7*2=28`. -/
theorem block_card_le_five_of_cost23
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (hlarge : ∀ i : Fin 8, 3 ≤ (B i).card)
    (hbudget : (∑ i : Fin 8, actualPairCost ((B i).card)) ≤ 23)
    (k : Fin 8) : (B k).card ≤ 5 := by
  by_contra hnot
  have h6 : 6 ≤ (B k).card := by omega
  have hkcost : 14 ≤ actualPairCost ((B k).card) :=
    fourteen_le_actualPairCost_of_six_le h6
  have herase_le : (∑ i ∈ (Finset.univ : Finset (Fin 8)).erase k, 2) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin 8)).erase k, actualPairCost ((B i).card) := by
    apply Finset.sum_le_sum
    intro i hi
    exact two_le_actualPairCost_of_three_le (hlarge i)
  have herase_card : ((Finset.univ : Finset (Fin 8)).erase k).card = 7 := by
    simp
  have hconst : (∑ i ∈ (Finset.univ : Finset (Fin 8)).erase k, 2) = 14 := by
    simp [herase_card]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin 8))
    (fun i => actualPairCost ((B i).card)) (Finset.mem_univ k)
  omega

#print axioms block_card_le_five_of_cost23



/-- Ambient form: if eight distinct large core blocks embed in an ambient large-block family
whose total true pair-cost is at most 23, then every ambient block has size at most five. -/
theorem ambient_block_card_le_five_of_cost23
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, actualPairCost ((A j).card)) ≤ 23)
    (k : Fin m) : (A k).card ≤ 5 := by
  by_contra hnot
  have h6 : 6 ≤ (A k).card := by omega
  have hkcost : 14 ≤ actualPairCost ((A k).card) :=
    fourteen_le_actualPairCost_of_six_le h6
  have hpoint : ∀ j : Fin m,
      2 + (if j = k then 12 else 0) ≤ actualPairCost ((A j).card) := by
    intro j
    by_cases hjk : j = k
    · subst j
      simpa using hkcost
    · simp [hjk]
      exact two_le_actualPairCost_of_three_le (hlarge j)
  have hsumle : (∑ j : Fin m, (2 + (if j = k then 12 else 0))) ≤
      ∑ j : Fin m, actualPairCost ((A j).card) := by
    apply Finset.sum_le_sum
    intro j hj
    exact hpoint j
  have hsplit : (∑ j : Fin m, (2 + (if j = k then 12 else 0))) =
      2 * m + 12 := by
    rw [Finset.sum_add_distrib]
    have hone : (∑ j : Fin m, if j = k then 12 else 0) = 12 := by simp
    have htwo : (∑ _j : Fin m, 2) = m * 2 := by simp
    rw [htwo, hone]
    omega
  have hm8 : 8 ≤ m := by
    have hle : Fintype.card (Fin 8) ≤ Fintype.card (Fin m) :=
      Fintype.card_le_of_injective embed hinj
    simp at hle
    exact hle
  omega

#print axioms ambient_block_card_le_five_of_cost23


/-- The exact reduction needed before using the executable truncated-cost geometric filter:
true pair-cost budget 23 over eight large blocks yields both the size range `3..5` and the
truncated-cost budget. -/
theorem size35_and_truncated_cost_le23_of_pair_cost23
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (hlarge : ∀ i : Fin 8, 3 ≤ (B i).card)
    (hbudget : (∑ i : Fin 8, actualPairCost ((B i).card)) ≤ 23) :
    (∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) ∧
      (∑ i : Fin 8, E19Order8ArithmeticGlue.costOf ((B i).card)) ≤ 23 := by
  have hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5 := by
    intro i
    exact ⟨hlarge i, block_card_le_five_of_cost23 B hlarge hbudget i⟩
  refine ⟨hsize,?_⟩
  have hsum : (∑ i : Fin 8, E19Order8ArithmeticGlue.costOf ((B i).card)) =
      ∑ i : Fin 8, actualPairCost ((B i).card) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [E19Order8GeometricProfile.costOf_eq_pair_cost_of_size (hsize i).1 (hsize i).2]
    rfl
  rw [hsum]
  exact hbudget

#print axioms size35_and_truncated_cost_le23_of_pair_cost23


end E19Order8LargeBlockCost
