import Order8GeometricProfile

/-!
# Exact core support from cost slack

If the incidence-cost lower bound uses all but at most one unit of the pair-cost budget, then
no incidence-minimal block can receive additional private padding.  Consequently the geometric
core support is exactly the baseline support determined by the point-clique incidence profile.
-/

namespace E19Order8CostSlackSupport

open Finset
open E19Order8CoverCounting
open E19Order8ArithmeticGlue
open E19Order8CoverProfileGlue
open E19Order8GeometricProfile

variable {α : Type*} [DecidableEq α]

/-- Cost slack at most one forces the summed block sizes to equal the incidence-minimal
baseline. -/
theorem sum_block_cards_eq_baseline_of_cost_slack
    (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hslack : 23 - incCost (incidenceList (pointCliqueCover B)) ≤ 1) :
    (∑ i : Fin 8, (B i).card) =
      24 + countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5 := by
  have hbase_le :
      24 + countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5 ≤
        ∑ i : Fin 8, (B i).card :=
    baseline_counts_le_sum_block_cards B linear hsize
  have hpad := sum_padding_cost_lower B linear hsize
  have hblockcost23 : (∑ i : Fin 8, costOf (B i).card) ≤ 23 := by
    have hblockcost_eq : (∑ i : Fin 8, costOf (B i).card) =
        ∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact costOf_eq_pair_cost_of_size (hsize i).1 (hsize i).2
    rw [hblockcost_eq]
    exact hpaircost
  have hci23 : incCost (incidenceList (pointCliqueCover B)) ≤ 23 :=
    incCost_le23_of_pair_cost_budget B linear hsize hpaircost
  have hcinc :
      3 * (∑ i : Fin 8, (B i).card) + incCost (incidenceList (pointCliqueCover B)) ≤
        23 + 3 * (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
          2 * countEq (incidenceList (pointCliqueCover B)) 5) := by
    omega
  have hdiffmul :
      3 * ((∑ i : Fin 8, (B i).card) -
        (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
          2 * countEq (incidenceList (pointCliqueCover B)) 5)) ≤
        23 - incCost (incidenceList (pointCliqueCover B)) := by
    omega
  have hdiff0 :
      (∑ i : Fin 8, (B i).card) -
        (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
          2 * countEq (incidenceList (pointCliqueCover B)) 5) = 0 := by
    omega
  omega

#print axioms sum_block_cards_eq_baseline_of_cost_slack

/-- Exact support when cost slack excludes all padding beyond the incidence-minimal baseline.
Here `q` is the number of point cliques, `x` total incidence, and the baseline is
`24+n4+2n5`. -/
theorem corePoints_card_eq_baseline_support_of_cost_slack
    (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hslack : 23 - incCost (incidenceList (pointCliqueCover B)) ≤ 1) :
    (corePoints B).card =
      (pointCliqueCover B).card +
        (24 + countEq (incidenceList (pointCliqueCover B)) 4 +
          2 * countEq (incidenceList (pointCliqueCover B)) 5) -
        (incidenceList (pointCliqueCover B)).sum := by
  have hsumB := sum_block_cards_eq_baseline_of_cost_slack B linear hsize hpaircost hslack
  have hsupEq := corePoints_card_eq_cover_add_sizes_sub_incidence B linear
  rw [hsumB] at hsupEq
  exact hsupEq

#print axioms corePoints_card_eq_baseline_support_of_cost_slack

end E19Order8CostSlackSupport
