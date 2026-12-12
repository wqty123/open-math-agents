import Order8GeometricProfile

set_option maxRecDepth 1000000

/-!
Geometric derivation of the order-8 arithmetic filter.

This file strengthens the earlier explicit support input: the support correction term is
derived from the actual block-size budget, exact-cover edge count, and geometric support.
-/

namespace E19Order8GeometricPermits

open Finset
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8ArithmeticGlue
open E19Order8GeometricProfile

variable {α : Type*} [DecidableEq α]
variable (B : Fin 8 → Finset α)

/-- Number of indexed geometric blocks of a fixed size. -/
def countBlockSize (n : Nat) : Nat :=
  ((Finset.univ : Finset (Fin 8)).filter fun i => (B i).card = n).card

theorem countBlockSize_eq_sum_indicator (n : Nat) :
    countBlockSize B n = ∑ i : Fin 8, (if (B i).card = n then 1 else 0) := by
  unfold countBlockSize
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_filter (fun i => (B i).card = n) (fun _ => 1)

/-- Extra size beyond the size-3 baseline. -/
def sizeExtra (n : Nat) : Nat := if n = 4 then 1 else if n = 5 then 2 else 0

theorem block_card_eq_three_add_sizeExtra
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) (i : Fin 8) :
    (B i).card = 3 + sizeExtra ((B i).card) := by
  have h3 := (hsize i).1
  have h5 := (hsize i).2
  unfold sizeExtra
  split_ifs <;> omega

theorem sum_sizeExtra_eq_counts
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    (∑ i : Fin 8, sizeExtra ((B i).card)) =
      countBlockSize B 4 + 2 * countBlockSize B 5 := by
  rw [countBlockSize_eq_sum_indicator B 4, countBlockSize_eq_sum_indicator B 5]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have h3 := (hsize i).1
  have h5 := (hsize i).2
  unfold sizeExtra
  split_ifs <;> omega

theorem sum_block_cards_eq_baseline_counts
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    (∑ i : Fin 8, (B i).card) =
      24 + countBlockSize B 4 + 2 * countBlockSize B 5 := by
  calc
    (∑ i : Fin 8, (B i).card) = ∑ i : Fin 8, (3 + sizeExtra ((B i).card)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact block_card_eq_three_add_sizeExtra B hsize i
    _ = 24 + (∑ i : Fin 8, sizeExtra ((B i).card)) := by
      rw [Finset.sum_add_distrib]
      have h3sum : (∑ _i : Fin 8, 3) = 24 := by simp
      rw [h3sum]
    _ = 24 + countBlockSize B 4 + 2 * countBlockSize B 5 := by
      rw [sum_sizeExtra_eq_counts B hsize]
      omega

/-- Extra incidence cost beyond the size-3 baseline. -/
def costExtra (n : Nat) : Nat := if n = 4 then 3 else if n = 5 then 7 else 0

theorem costOf_block_eq_two_add_costExtra
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) (i : Fin 8) :
    costOf ((B i).card) = 2 + costExtra ((B i).card) := by
  have h3 := (hsize i).1
  have h5 := (hsize i).2
  unfold costOf costExtra
  split_ifs <;> omega

theorem sum_costExtra_eq_counts
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    (∑ i : Fin 8, costExtra ((B i).card)) =
      3 * countBlockSize B 4 + 7 * countBlockSize B 5 := by
  rw [countBlockSize_eq_sum_indicator B 4, countBlockSize_eq_sum_indicator B 5]
  have hdist :
      (∑ i : Fin 8,
          (3 * (if (B i).card = 4 then 1 else 0) +
            7 * (if (B i).card = 5 then 1 else 0))) =
        3 * (∑ i : Fin 8, (if (B i).card = 4 then 1 else 0)) +
          7 * (∑ i : Fin 8, (if (B i).card = 5 then 1 else 0)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [← hdist]
  apply Finset.sum_congr rfl
  intro i hi
  have h3 := (hsize i).1
  have h5 := (hsize i).2
  unfold costExtra
  split_ifs <;> omega

theorem sum_block_costs_eq_baseline_counts
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    (∑ i : Fin 8, costOf ((B i).card)) =
      16 + 3 * countBlockSize B 4 + 7 * countBlockSize B 5 := by
  calc
    (∑ i : Fin 8, costOf ((B i).card)) =
        ∑ i : Fin 8, (2 + costExtra ((B i).card)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact costOf_block_eq_two_add_costExtra B hsize i
    _ = 16 + (∑ i : Fin 8, costExtra ((B i).card)) := by
      rw [Finset.sum_add_distrib]
      have h2sum : (∑ _i : Fin 8, 2) = 16 := by simp
      rw [h2sum]
    _ = 16 + 3 * countBlockSize B 4 + 7 * countBlockSize B 5 := by
      rw [sum_costExtra_eq_counts B hsize]
      omega

/-- The cost budget leaves only the four possible size-excess patterns. -/
theorem block_size_count_cases_of_cost_budget
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, costOf ((B i).card)) ≤ 23) :
    (countBlockSize B 4 = 0 ∧ countBlockSize B 5 = 0) ∨
    (countBlockSize B 4 = 1 ∧ countBlockSize B 5 = 0) ∨
    (countBlockSize B 4 = 2 ∧ countBlockSize B 5 = 0) ∨
    (countBlockSize B 4 = 0 ∧ countBlockSize B 5 = 1) := by
  have hsum := sum_block_costs_eq_baseline_counts B hsize
  omega


/-- Total incidence is bounded above by summed geometric block sizes. -/
theorem incidence_sum_le_sum_block_cards
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1) :
    (incidenceList (pointCliqueCover B)).sum ≤ ∑ i : Fin 8, (B i).card := by
  rw [incidenceList_sum_eq_sum_incidenceAt B]
  apply Finset.sum_le_sum
  intro i hi
  rw [incidenceAt_pointCliqueCover_eq_shared_card B linear i]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- Every graph edge lying in an order-8 clique of size at most five accounts for at most
two units of vertex incidence. -/
theorem graph_edgesOfIn_card_le_two_mul_card
    (C : Finset (Fin 8)) (h : IsOrder8Clique C) :
    (edgesOfIn graphEdges C).card ≤ 2 * C.card := by
  revert C
  decide

theorem graphEdges_card23 : graphEdges.card = 23 := by
  decide

/-- Exact-cover edge counting gives the needed lower bound on total dual incidence. -/
theorem twelve_le_incidence_sum_of_exactCover
    (hcover : ExactCover graphEdges (pointCliqueCover B))
    (hclique : ∀ C ∈ pointCliqueCover B, IsOrder8Clique C) :
    12 ≤ (incidenceList (pointCliqueCover B)).sum := by
  let F := pointCliqueCover B
  have hcount := exactCover_card_eq_sum_edgesOfIn graphEdges F hcover
  have h23 : graphEdges.card = 23 := graphEdges_card23
  have hsumle :
      (∑ C ∈ F, (edgesOfIn graphEdges C).card) ≤ 2 * ∑ C ∈ F, C.card := by
    calc
      (∑ C ∈ F, (edgesOfIn graphEdges C).card) ≤ ∑ C ∈ F, 2 * C.card := by
        apply Finset.sum_le_sum
        intro C hC
        exact graph_edgesOfIn_card_le_two_mul_card C (hclique C hC)
      _ = 2 * ∑ C ∈ F, C.card := by
        rw [Finset.mul_sum]
  have hx : (incidenceList F).sum = ∑ C ∈ F, C.card :=
    incidenceList_sum_eq_sum_clique_cards F
  change 12 ≤ (incidenceList F).sum
  omega


/-- End-to-end geometric proof of the executable arithmetic filter.  Unlike the earlier
profile interface, the support correction term is not assumed: it is derived from the actual
geometric support, exact-cover incidence lower bound, and block-size cost budget. -/
theorem pointCliqueCover_permitsArithmetic_of_geometry
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, costOf ((B i).card)) ≤ 23)
    (hsupport : 12 ≤ (corePoints B).card) :
    E19Order8CoverCounting.Aggregate.permitsArithmetic
      [countAA (pointCliqueCover B), countAB (pointCliqueCover B), countBB (pointCliqueCover B),
       countAAB (pointCliqueCover B), countABB (pointCliqueCover B), countBBB (pointCliqueCover B),
       countAABB (pointCliqueCover B), countABBB (pointCliqueCover B), countAABBB (pointCliqueCover B)] = true := by
  let F := pointCliqueCover B
  let q := F.card
  let x := (incidenceList F).sum
  let a := countBlockSize B 4
  let b := countBlockSize B 5
  have hpkg := pointCliqueCover_exact_cover_package B linear adj_iff
  have hclique : ∀ C ∈ F, IsOrder8Clique C := hpkg.2.1
  have hsizeclique : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5 := hpkg.2.2
  have hcases : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨
      (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
    exact block_size_count_cases_of_cost_budget B hsize hcost
  have hxlo : 12 ≤ x := by
    exact twelve_le_incidence_sum_of_exactCover B hpkg.1 hclique
  have hsizesum : (∑ i : Fin 8, (B i).card) = 24 + a + 2 * b := by
    exact sum_block_cards_eq_baseline_counts B hsize
  have hxupper0 : x ≤ ∑ i : Fin 8, (B i).card := by
    exact incidence_sum_le_sum_block_cards B linear
  have hxhi : x ≤ 24 + a + 2 * b := by
    omega
  have hsupportgeom : (corePoints B).card = q + (24 + a + 2 * b) - x := by
    have hsup := corePoints_card_eq_cover_add_sizes_sub_incidence B linear
    change (corePoints B).card = q + (∑ i : Fin 8, (B i).card) - x at hsup
    rw [hsizesum] at hsup
    exact hsup
  have hsupport' : 12 ≤ q + 24 + a + 2 * b - x := by
    omega
  have hpure : permitsCombinedArithmetic q x = true :=
    permitsCombinedArithmetic_of_size_profile q x a b hcases hxlo hxhi hsupport'
  have hq : E19Order8CoverCounting.Aggregate.aggregateQ (shapeVector F) = q :=
    aggregateQ_shapeVector_eq_card F hclique hsizeclique
  have hxagg : E19Order8CoverCounting.Aggregate.aggregateXA (shapeVector F) +
      E19Order8CoverCounting.Aggregate.aggregateXB (shapeVector F) = x :=
    aggregateXA_add_XB_shapeVector_eq_incidence_sum F hclique hsizeclique
  change E19Order8CoverCounting.Aggregate.permitsArithmetic (shapeVector F) = true
  unfold E19Order8CoverCounting.Aggregate.permitsArithmetic
  rw [hq, hxagg]
  exact hpure

#print axioms pointCliqueCover_permitsArithmetic_of_geometry

#print axioms incidence_sum_le_sum_block_cards
#print axioms twelve_le_incidence_sum_of_exactCover

#print axioms sum_block_cards_eq_baseline_counts
#print axioms sum_block_costs_eq_baseline_counts
#print axioms block_size_count_cases_of_cost_budget

end E19Order8GeometricPermits
