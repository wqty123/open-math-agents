import Mathlib

/-!
Concrete legality predicate for anchored highclique extension enumeration.

The key monotone invariants are block size, pairwise linearity, and the cumulative excess-cost
budget.  Support is deliberately **not** part of one-step legality: support is a terminal
selection condition and is not monotone in the required prefix form.
-/

namespace E19HighcliqueLegality

open Finset

/-- Cost contribution of a large block of size `3/4/5`. -/
def costOfLarge : ℕ → ℕ
  | 3 => 2
  | 4 => 5
  | _ => 9

def costF (W : Finset (Finset (Fin 13))) : ℕ :=
  ∑ U ∈ W, costOfLarge U.card

/-- One-step anchored-extension legality.  These conditions are exactly the monotone invariants
inherited by every prefix of a linear exact large-block family. -/
def Legal (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧
    (∀ U ∈ W, (B ∩ U).card ≤ 1) ∧
    costF W + costOfLarge B.card ≤ 23

/-- Every nonmember block of a valid large family is a legal addition to every prefix of that
family.  This is the concrete instantiation needed for `reach_large_family`'s `hlegal`. -/
theorem legal_of_exact_large_family
    (Hlarge : Finset (Finset (Fin 13)))
    (hsize : ∀ A ∈ Hlarge, 3 ≤ A.card ∧ A.card ≤ 5)
    (hlin : ∀ A ∈ Hlarge, ∀ B ∈ Hlarge, A ≠ B → (A ∩ B).card ≤ 1)
    (hcost : costF Hlarge ≤ 23)
    (W : Finset (Finset (Fin 13))) (hW : W ⊆ Hlarge)
    (B : Finset (Fin 13)) (hB : B ∈ Hlarge) (hBW : B ∉ W) :
    Legal W B := by
  refine ⟨(hsize B hB).1, (hsize B hB).2, ?_, ?_⟩
  · intro U hU
    exact hlin B hB U (hW hU) (fun hEq => hBW (hEq ▸ hU))
  · have hsubcost : costF (insert B W) ≤ costF Hlarge := by
      apply Finset.sum_le_sum_of_subset
      exact insert_subset hB hW
    unfold costF at hsubcost hcost ⊢
    rw [Finset.sum_insert hBW] at hsubcost
    omega

/-- The same theorem in the exact argument shape used by the reachability skeleton. -/
theorem legal_step_inputs_of_exact_large_family
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : costF (L.filter fun b => 3 ≤ b.card) ≤ 23)
    (W : Finset (Finset (Fin 13)))
    (hW : W ⊆ L.filter (fun b => 3 ≤ b.card))
    (B : Finset (Fin 13)) (hB : B ∈ L.filter (fun b => 3 ≤ b.card)) (hBW : B ∉ W) :
    Legal W B := by
  apply legal_of_exact_large_family (L.filter fun b => 3 ≤ b.card)
      hsize _ hcost W hW B hB hBW
  intro A hA U hU hne
  exact hlin A (mem_filter.mp hA).1 U (mem_filter.mp hU).1 hne

/-- Cost written as `choose(size,2)-1` agrees with the step cost on the large-block range. -/
theorem costOfLarge_eq_choose_sub_one {s : ℕ} (h3 : 3 ≤ s) (h5 : s ≤ 5) :
    costOfLarge s = s.choose 2 - 1 := by
  interval_cases s <;> decide

#print axioms legal_of_exact_large_family
#print axioms legal_step_inputs_of_exact_large_family

end E19HighcliqueLegality
