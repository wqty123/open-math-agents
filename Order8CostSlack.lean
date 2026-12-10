import Order8GeometricProfile

/-!
Cost-slack arithmetic for order-8 lowclique covers.

The exact-cover scan shows that the incidence-minimal cost is at least `22` in every
surviving terminal case.  This file formalizes why that leaves no room for extra blocks or
for private padding beyond the incidence-minimal size-3 baseline.
-/

namespace E19Order8CostSlack

open Finset
open E19Order8ArithmeticGlue
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8GeometricProfile

/-- Deficit of an incidence count below the size-3 baseline. -/
def incDeficit (x : Nat) : Nat := if x < 3 then 3 - x else 0

/-- Pure finite arithmetic: once a block has more private padding than the baseline deficit,
its cost is at least three above the incidence-minimal cost. -/
theorem costOf_add_three_le_of_excess_padding
    (x p n : Nat) (hx : x ≤ 5) (hp : p ≤ 5) (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    (hsum : n = x + p) (hextra : incDeficit x < p) :
    costOf x + 3 ≤ costOf n := by
  interval_cases x <;> interval_cases p <;> interval_cases n <;>
    simp [incDeficit, costOf] at hextra ⊢ <;> omega

/-- Geometric version of the padding penalty for one block. -/
theorem costOf_block_add_three_le_of_excess_private
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) (i : Fin 8)
    (hextra : incDeficit (incidenceAt (pointCliqueCover B) i) <
      (privatePointsInBlock B i).card) :
    costOf (incidenceAt (pointCliqueCover B) i) + 3 ≤ costOf ((B i).card) := by
  let x := incidenceAt (pointCliqueCover B) i
  let p := (privatePointsInBlock B i).card
  let n := (B i).card
  have hsum : n = x + p := by
    dsimp [n, x, p]
    exact block_card_eq_incidence_add_private B linear i
  have hxn : x ≤ n := by
    rw [hsum]
    exact Nat.le_add_right x p
  have hp5 : p ≤ 5 := by
    rw [hsum] at hxn
    have hn5 := (hsize i).2
    omega
  exact costOf_add_three_le_of_excess_padding x p n
    (hxn.trans (hsize i).2) hp5 (hsize i).1 (hsize i).2 hsum hextra

/-- The cost of the incidence profile written as a finite sum over the eight core blocks. -/
theorem sum_costOf_incidenceAt_eq_incCost
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α) :
    (∑ i : Fin 8, costOf (incidenceAt (pointCliqueCover B) i)) =
      incCost (incidenceList (pointCliqueCover B)) := by
  rw [incCost, incidenceList]
  have hmap : ((List.finRange 8).map fun i => incidenceAt (pointCliqueCover B) i).map costOf =
      (List.finRange 8).map fun i => costOf (incidenceAt (pointCliqueCover B) i) := by
    rw [List.map_map]
    rfl
  rw [hmap, finRange_map_sum_eq_finset_sum]

/-- If any block carries private padding beyond its incidence-minimal baseline, then the
actual core cost exceeds the incidence-minimal cost by at least three. -/
theorem incCost_add_three_le_block_costs_of_excess_private
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (j : Fin 8)
    (hextra : incDeficit (incidenceAt (pointCliqueCover B) j) <
      (privatePointsInBlock B j).card) :
    incCost (incidenceList (pointCliqueCover B)) + 3 ≤
      ∑ i : Fin 8, costOf ((B i).card) := by
  let xc : Fin 8 → Nat := fun i => incidenceAt (pointCliqueCover B) i
  let xcost : Fin 8 → Nat := fun i => costOf (xc i)
  let acost : Fin 8 → Nat := fun i => costOf ((B i).card)
  have hbase : ∀ i ∈ (Finset.univ : Finset (Fin 8)), xcost i ≤ acost i := by
    intro i hi
    have hle : xc i ≤ (B i).card := by
      dsimp [xc]
      rw [incidenceAt_pointCliqueCover_eq_shared_card B linear i]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    dsimp [xcost, acost]
    exact costOf_le_of_le_five hle (hsize i).2
  have hj : xcost j + 3 ≤ acost j := by
    dsimp [xcost, acost, xc]
    exact costOf_block_add_three_le_of_excess_private B linear hsize j hextra
  have hsplit_a : (∑ i : Fin 8, acost i) =
      acost j + ∑ i ∈ Finset.univ.erase j, acost i := by
    rw [Finset.add_sum_erase Finset.univ acost (Finset.mem_univ j)]
  have hsplit_x : (∑ i : Fin 8, xcost i) =
      xcost j + ∑ i ∈ Finset.univ.erase j, xcost i := by
    rw [Finset.add_sum_erase Finset.univ xcost (Finset.mem_univ j)]
  have hrest : (∑ i ∈ Finset.univ.erase j, xcost i) ≤
      ∑ i ∈ Finset.univ.erase j, acost i := by
    apply Finset.sum_le_sum
    intro i hi
    exact hbase i (Finset.mem_univ i)
  have hmain : (∑ i : Fin 8, xcost i) + 3 ≤ ∑ i : Fin 8, acost i := by
    rw [hsplit_x, hsplit_a]
    omega
  rw [← sum_costOf_incidenceAt_eq_incCost B]
  exact hmain

/-- Consequently, when the incidence-minimal cost is at least `22` and the actual core-cost
budget is at most `23`, no block can carry excess private padding. -/
theorem no_excess_private_of_incCost22_budget
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, costOf ((B i).card)) ≤ 23)
    (hinc22 : 22 ≤ incCost (incidenceList (pointCliqueCover B)))
    (i : Fin 8) :
    (privatePointsInBlock B i).card ≤
      incDeficit (incidenceAt (pointCliqueCover B) i) := by
  by_contra hnot
  have hextra : incDeficit (incidenceAt (pointCliqueCover B) i) <
      (privatePointsInBlock B i).card := by omega
  have hpen := incCost_add_three_le_block_costs_of_excess_private B linear hsize i hextra
  omega

/-- The baseline private padding is unavoidable: a size-at-least-3 block with incidence `x`
must carry at least `incDeficit x` private points. -/
theorem incDeficit_le_private_card
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) (i : Fin 8) :
    incDeficit (incidenceAt (pointCliqueCover B) i) ≤
      (privatePointsInBlock B i).card := by
  have hsum := block_card_eq_incidence_add_private B linear i
  have h3 := (hsize i).1
  unfold incDeficit
  split_ifs <;> omega

/-- Under the cost-slack exclusion of excess padding, the geometric core support is exactly
the executable `lsup` value: point-clique count plus the incidence deficits. -/
theorem corePoints_card_eq_cover_add_deficit_sum_of_budget
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, costOf ((B i).card)) ≤ 23)
    (hinc22 : 22 ≤ incCost (incidenceList (pointCliqueCover B))) :
    (corePoints B).card =
      (pointCliqueCover B).card +
        ∑ i : Fin 8, incDeficit (incidenceAt (pointCliqueCover B) i) := by
  have hpriv_eq : ∀ i : Fin 8,
      (privatePointsInBlock B i).card =
        incDeficit (incidenceAt (pointCliqueCover B) i) := by
    intro i
    exact Nat.le_antisymm
      (no_excess_private_of_incCost22_budget B linear hsize hcost hinc22 i)
      (incDeficit_le_private_card B linear hsize i)
  rw [corePoints_card_eq_pointCliqueCover_add_private_sum B linear]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact hpriv_eq i

end E19Order8CostSlack
