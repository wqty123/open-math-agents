import Order8PositiveExactCoverScan
import Order8CostSlackSupport
import Order8LargeBlockCost

/-!
# Arithmetic interface of the positive exact-cover scan

The scan compresses covers by `incSupportVec`.  Geometric support arithmetic instead uses the
baseline expression `24+n4+2n5-x`.  This file proves the exact list arithmetic identifying the
two expressions for length-eight incidence profiles bounded by five.
-/

namespace Order8BitDFS
namespace PositiveScan

open E19Order8ArithmeticGlue

theorem deficit_sum_add_sum_eq_baseline (xs : List Nat) (hbnd : ∀ x ∈ xs, x ≤ 5) :
    (xs.map deficit).sum + xs.sum = 3 * xs.length + countEq xs 4 + 2 * countEq xs 5 := by
  induction xs with
  | nil => simp [countEq]
  | cons x xs ih =>
      have hx : x ≤ 5 := hbnd x (by simp)
      have hxs : ∀ y ∈ xs, y ≤ 5 := by
        intro y hy
        exact hbnd y (by simp [hy])
      have ih' := ih hxs
      rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_cons,
        countEq_cons x 4 xs, countEq_cons x 5 xs]
      have hhead : deficit x + x =
          3 + (if x = 4 then 1 else 0) + 2 * (if x = 5 then 1 else 0) := by
        unfold deficit
        split_ifs <;> omega
      omega

#print axioms deficit_sum_add_sum_eq_baseline

/-- The scan's support compressor is exactly the geometric baseline-support expression. -/
theorem incSupportVec_eq_baseline_support
    (q : Nat) (xs : List Nat)
    (hlen : xs.length = 8) (hbnd : ∀ x ∈ xs, x ≤ 5) :
    incSupportVec q xs =
      q + (24 + countEq xs 4 + 2 * countEq xs 5) - xs.sum := by
  have hadd := deficit_sum_add_sum_eq_baseline xs hbnd
  have hxle : xs.sum ≤ 24 + countEq xs 4 + 2 * countEq xs 5 := by
    have hb := sum_le_profile_bound_expanded xs hbnd
    omega
  unfold incSupportVec
  omega

#print axioms incSupportVec_eq_baseline_support


theorem addVec_length_of_eq_length (xs ys : List Nat) (hlen : xs.length = ys.length) :
    (addVec xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp [addVec] at hlen ⊢
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp [addVec] at hlen ⊢
          exact ih ys hlen

theorem getD_addVec_of_eq_length (xs ys : List Nat) (hlen : xs.length = ys.length) (i : Nat) :
    (addVec xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction i generalizing xs ys with
  | zero =>
      cases xs <;> cases ys <;> simp [addVec] at hlen ⊢
  | succ i ih =>
      cases xs with
      | nil =>
          cases ys <;> simp [addVec] at hlen ⊢
      | cons x xs =>
          cases ys with
          | nil => simp at hlen
          | cons y ys =>
              simp [addVec] at hlen ⊢
              exact ih xs ys hlen

theorem costNib_mono {a b : Nat} (h : a ≤ b) : costNib a ≤ costNib b := by
  unfold costNib
  split_ifs <;> omega

theorem incCostVec_mono_of_eq_length (xs ys : List Nat) (hlen : xs.length = ys.length)
    (hpoint : ∀ i, xs.getD i 0 ≤ ys.getD i 0) :
    incCostVec xs ≤ incCostVec ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp [incCostVec] at hlen ⊢
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp [incCostVec] at hlen ⊢
          have hxy : costNib x ≤ costNib y := costNib_mono (hpoint 0)
          have htail : ∀ i, xs.getD i 0 ≤ ys.getD i 0 := by
            intro i
            have h := hpoint (i+1)
            simpa [List.getD_cons_succ] using h
          have hrest := ih ys hlen htail
          exact Nat.add_le_add hxy hrest

#print axioms getD_addVec_of_eq_length
#print axioms costNib_mono
#print axioms incCostVec_mono_of_eq_length

/-- Every kernel candidate row covers at least one edge. -/
theorem candEdge_ne_zero (c : Fin 79) : candEdges.getD c.val 0 ≠ 0 := by
  fin_cases c <;> decide +kernel

#print axioms candEdge_ne_zero

/-- Cost viability of a candidate follows from componentwise domination by the final incidence
vector. -/
theorem incCostVec_addVec_le_of_componentwise_final
    (xs cand final : List Nat)
    (hlenx : xs.length = 8) (hlenc : cand.length = 8) (hlenf : final.length = 8)
    (hpoint : ∀ i, (addVec xs cand).getD i 0 ≤ final.getD i 0)
    (hfinal : incCostVec final ≤ 23) :
    incCostVec (addVec xs cand) ≤ 23 := by
  have hlenxc : (addVec xs cand).length = final.length := by
    rw [addVec_length_of_eq_length xs cand (by omega), hlenx, hlenf]
  exact (incCostVec_mono_of_eq_length (addVec xs cand) final hlenxc hpoint).trans hfinal

#print axioms incCostVec_addVec_le_of_componentwise_final

/-- The scan incidence cost is definitionally the geometric incidence cost. -/
theorem incCostVec_eq_incCost (xs : List Nat) :
    incCostVec xs = E19Order8ArithmeticGlue.incCost xs := rfl

open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8GeometricProfile

/-- Geometric core support equals the scan support compressor whenever incidence-cost slack is
at most one. -/
theorem corePoints_card_eq_incSupportVec_of_cost_slack
    {α : Type*} [DecidableEq α]
    (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hslack : 23 - incCost (incidenceList (pointCliqueCover B)) ≤ 1) :
    (corePoints B).card =
      incSupportVec (pointCliqueCover B).card (incidenceList (pointCliqueCover B)) := by
  let xs := incidenceList (pointCliqueCover B)
  have hbnd : ∀ y ∈ xs, y ≤ 5 := by
    intro y hy
    dsimp [xs] at hy
    rw [incidenceList, List.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    have hle : incidenceAt (pointCliqueCover B) i ≤ (B i).card := by
      rw [incidenceAt_pointCliqueCover_eq_shared_card B linear i]
      exact Finset.card_le_card (Finset.filter_subset _ _)
    exact hle.trans (hsize i).2
  have hlen : xs.length = 8 := by simp [xs, incidenceList]
  have hbase := E19Order8CostSlackSupport.corePoints_card_eq_baseline_support_of_cost_slack
    B linear hsize hpaircost hslack
  have hscan := incSupportVec_eq_baseline_support (pointCliqueCover B).card xs hlen hbnd
  dsimp [xs] at hscan
  exact hbase.trans hscan.symm

#print axioms corePoints_card_eq_incSupportVec_of_cost_slack

/-- The arithmetic consequence compressed into positive-scan full leaves: high incidence cost
and low scan support imply geometric core support at most eleven. -/
theorem corePoints_card_le11_of_positive_leaf
    {α : Type*} [DecidableEq α]
    (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hci22 : 22 ≤ incCostVec (incidenceList (pointCliqueCover B)))
    (hlow : incSupportVec (pointCliqueCover B).card (incidenceList (pointCliqueCover B)) ≤ 11) :
    (corePoints B).card ≤ 11 := by
  have hci22geom : 22 ≤ incCost (incidenceList (pointCliqueCover B)) := by
    rw [← incCostVec_eq_incCost]
    exact hci22
  have hslack : 23 - incCost (incidenceList (pointCliqueCover B)) ≤ 1 := by omega
  have heq := corePoints_card_eq_incSupportVec_of_cost_slack B linear hsize hpaircost hslack
  omega

#print axioms corePoints_card_le11_of_positive_leaf

/-- Direct contradiction with exact geometric core support twelve or thirteen. -/
theorem false_of_core_support12or13_positive_leaf
    {α : Type*} [DecidableEq α]
    (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hci22 : 22 ≤ incCostVec (incidenceList (pointCliqueCover B)))
    (hlow : incSupportVec (pointCliqueCover B).card (incidenceList (pointCliqueCover B)) ≤ 11)
    (hsupport : (corePoints B).card = 12 ∨ (corePoints B).card = 13) :
    False := by
  have hle := corePoints_card_le11_of_positive_leaf B linear hsize hpaircost hci22 hlow
  rcases hsupport with h | h <;> omega

#print axioms false_of_core_support12or13_positive_leaf

/-- Lower-size-only form of the positive-leaf contradiction.  The upper size bound is derived
from the true pair-cost budget rather than assumed. -/
theorem false_of_core_support12or13_positive_leaf_lower
    {α : Type*} [DecidableEq α]
    (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hlarge : ∀ i : Fin 8, 3 ≤ (B i).card)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hci22 : 22 ≤ incCostVec (incidenceList (pointCliqueCover B)))
    (hlow : incSupportVec (pointCliqueCover B).card (incidenceList (pointCliqueCover B)) ≤ 11)
    (hsupport : (corePoints B).card = 12 ∨ (corePoints B).card = 13) :
    False := by
  have hbudget : (∑ i : Fin 8,
      E19Order8LargeBlockCost.actualPairCost ((B i).card)) ≤ 23 := by
    simpa [E19Order8LargeBlockCost.actualPairCost] using hpaircost
  have hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5 := by
    intro i
    exact ⟨hlarge i,
      E19Order8LargeBlockCost.block_card_le_five_of_cost23 B hlarge hbudget i⟩
  exact false_of_core_support12or13_positive_leaf B linear hsize hpaircost hci22 hlow hsupport

#print axioms false_of_core_support12or13_positive_leaf_lower

end PositiveScan
end Order8BitDFS
