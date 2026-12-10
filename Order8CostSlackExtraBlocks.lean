import Order8LargeBlockCost
import Order8CostSlackSupport

/-!
# Cost-slack exclusion of extra large blocks

If the eight core blocks already force incidence cost at least 22, then a global true-pair-cost
budget of 23 leaves fewer than two units of slack.  Any additional ambient large block costs at
least two, so no such extra block can occur.
-/

namespace E19Order8CostSlackExtraBlocks

open Finset
open E19Order8CoverCounting
open E19Order8ArithmeticGlue
open E19Order8CoverProfileGlue
open E19Order8GeometricProfile
open E19Order8LargeBlockCost

/-- An extra ambient large block is impossible once core incidence cost is at least 22. -/
theorem false_of_extra_large_block_of_incCost22
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j →
      ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, actualPairCost ((A j).card)) ≤ 23)
    (hci22 : 22 ≤ incCost (incidenceList (pointCliqueCover fun i => A (embed i))))
    (j : Fin m) (hjoutside : ∀ i : Fin 8, embed i ≠ j) :
    False := by
  have hsizeA : ∀ k : Fin m, (A k).card ≤ 5 :=
    fun k => ambient_block_card_le_five_of_cost23 A embed hinj hlarge hbudget k
  have hsizeCore : ∀ i : Fin 8, (A (embed i)).card ≤ 5 := fun i => hsizeA (embed i)
  have hincle := incCost_incidenceList_le_block_costs (fun i => A (embed i)) linear hsizeCore
  have hcorecost_eq :
      (∑ i : Fin 8, costOf ((A (embed i)).card)) =
        ∑ i : Fin 8, actualPairCost ((A (embed i)).card) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [costOf_eq_pair_cost_of_size (hlarge (embed i)) (hsizeCore i)]
    rfl
  let cost : Fin m → Nat := fun k => actualPairCost ((A k).card)
  let imageCore : Finset (Fin m) := Finset.univ.image embed
  have hjnot : j ∉ imageCore := by
    simp [imageCore]
    intro i
    exact hjoutside i
  have hsub : insert j imageCore ⊆ (Finset.univ : Finset (Fin m)) := by
    intro x hx
    simp
  have hsumS_le :
      (∑ x ∈ insert j imageCore, cost x) ≤ ∑ x : Fin m, cost x := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
  have hsuminsert :
      (∑ x ∈ insert j imageCore, cost x) =
        cost j + ∑ x ∈ imageCore, cost x := by
    rw [Finset.sum_insert hjnot]
  have himage :
      (∑ x ∈ imageCore, cost x) = ∑ i : Fin 8, cost (embed i) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    exact hinj hxy
  have hjc : 2 ≤ cost j := two_le_actualPairCost_of_three_le (hlarge j)
  have hcorele : 22 ≤ ∑ i : Fin 8, cost (embed i) := by
    calc
      22 ≤ ∑ i : Fin 8, costOf ((A (embed i)).card) := hci22.trans hincle
      _ = ∑ i : Fin 8, actualPairCost ((A (embed i)).card) := hcorecost_eq
      _ = ∑ i : Fin 8, cost (embed i) := rfl
  have hglob : (∑ x : Fin m, cost x) = ∑ j : Fin m, actualPairCost ((A j).card) := rfl
  have hcoreeq : (∑ i : Fin 8, cost (embed i)) =
      ∑ i : Fin 8, actualPairCost ((A (embed i)).card) := rfl
  omega

#print axioms false_of_extra_large_block_of_incCost22

/-- Under the same high-incidence-cost slack, the ambient number of large blocks must be exactly
eight. -/
theorem eq_eight_of_incCost22
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j →
      ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, actualPairCost ((A j).card)) ≤ 23)
    (hci22 : 22 ≤ incCost (incidenceList (pointCliqueCover fun i => A (embed i)))) :
    m = 8 := by
  have hm8 : 8 ≤ m := by
    have hle : Fintype.card (Fin 8) ≤ Fintype.card (Fin m) :=
      Fintype.card_le_of_injective embed hinj
    simp at hle
    exact hle
  by_contra hne
  have hlt : 8 < m := by omega
  let imageCore : Finset (Fin m) := Finset.univ.image embed
  have hex : ∃ j : Fin m, j ∉ imageCore := by
    by_contra hno
    have hall : ∀ j : Fin m, j ∈ imageCore := not_exists_not.mp hno
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ imageCore := by
      intro j hjmem
      exact hall j
    have hcardle := Finset.card_le_card hsub
    have himcard : imageCore.card = 8 := by
      dsimp [imageCore]
      rw [Finset.card_image_of_injective Finset.univ hinj]
      simp
    have hcarduniv : (Finset.univ : Finset (Fin m)).card = m := by simp
    omega
  obtain ⟨j,hjnotmem⟩ := hex
  have hjoutside : ∀ i : Fin 8, embed i ≠ j := by
    intro i hij
    apply hjnotmem
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hij⟩
  exact false_of_extra_large_block_of_incCost22 A embed hinj linear hlarge hbudget hci22 j hjoutside

#print axioms eq_eight_of_incCost22

end E19Order8CostSlackExtraBlocks
