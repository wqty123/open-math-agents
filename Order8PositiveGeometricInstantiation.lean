import Order8PositiveScanReflection
import Order8PositiveRowMapping

/-!
# Geometric root instantiation of the positive exact-cover scan

This file converts the geometric point-clique cover of eight core blocks into the row-level
`RowCompletion` invariant consumed by `positiveTree_sound`.
-/

namespace Order8BitDFS
namespace PositiveScan

open Order8SemanticReflection
open E19Order8ArithmeticGlue
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8GeometricProfile

theorem candIncVec_getD_eq_zero_of_eight_le (ci i : Nat) (hi : 8 ≤ i) :
    (candIncVec ci).getD i 0 = 0 := by
  apply List.getD_eq_default
  rw [length_candIncVec]
  exact hi

theorem zeroVec_getD (i : Nat) : (List.replicate 8 0).getD i 0 = 0 := by
  by_cases hi : i < 8
  · rw [List.getD_eq_getElem _ _ (by simp [hi])]
    exact List.getElem_replicate (by simp [hi])
  · apply List.getD_eq_default
    simp
    omega

/-- Root row-completion invariant for the geometric point-clique cover.  The explicit final
incidence vector is the rowwise vector; the next theorem rewrites it to the semantic incidence
profile. -/
theorem rowCompletion_root_pointCliqueCover
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23) :
    RowCompletion (edgeSetOfMask 0) (List.replicate 8 0) 0
      (pointCliqueCover B).card
      (rowIncidenceVector (rowIndexedFamily (pointCliqueCover B)))
      (rowIndexedFamily (pointCliqueCover B)) := by
  let F := pointCliqueCover B
  let T := rowIndexedFamily F
  change RowCompletion (edgeSetOfMask 0) (List.replicate 8 0) 0
    F.card (rowIncidenceVector T) T
  have hcover : ExactCover graphEdges F := pointCliqueCover_exactCover B linear adj_iff
  have hclique : ∀ C ∈ F, IsOrder8Clique C := pointCliqueCover_all_clique B adj_iff
  have hsizeF : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5 := pointCliqueCover_sizes B adj_iff
  have hcovempty : edgeSetOfMask 0 = (∅ : Finset (Fin 23)) := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have hbit := (mem_edgeSetOfMask 0 e).mp he
    simp at hbit
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    rw [hcovempty]
    exact Finset.disjoint_empty_right (rowEdgeSet c)
  · intro r hr r2 hr2 hne
    have hp := rowIndexed_pairwise_disjoint_edgeSet F 0 hcover hclique hsizeF
    exact hp r hr r2 hr2 hne
  · rw [hcovempty, Finset.empty_union]
    exact rowIndexed_biUnion_edgeSet_eq_univ F 0 hcover hclique hsizeF
  · have hcard : T.card = F.card := rowIndexedFamily_card F hclique hsizeF
    omega
  · simp
  · exact rowIncidenceVector_length T
  · intro i
    by_cases hi : i < 8
    · rw [zeroVec_getD i]
      simp [rowIncidenceVector, hi]
    · have hi8 : 8 ≤ i := Nat.le_of_not_lt hi
      have hsumzero : (∑ c ∈ T, (candIncVec c.val).getD i 0) = 0 := by
        apply Finset.sum_eq_zero
        intro c hc
        exact candIncVec_getD_eq_zero_of_eight_le c.val i hi8
      have hfinalzero : (rowIncidenceVector T).getD i 0 = 0 := by
        apply List.getD_eq_default
        rw [rowIncidenceVector_length]
        exact hi8
      rw [zeroVec_getD i, hsumzero, hfinalzero]
  · intro i
    by_cases hi : i < 8
    · let v : Fin 8 := ⟨i,hi⟩
      have hvec := rowIncidenceVector_rowIndexed_eq_incidenceList F hclique hsizeF
      have hget := congrArg (fun xs : List Nat => xs.getD i 0) hvec
      have hincbound : incidenceAt F v ≤ 5 := by
        dsimp [F]
        rw [incidenceAt_pointCliqueCover_eq_shared_card B linear v]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hsize v).2
      have hilist : (incidenceList F).getD i 0 = incidenceAt F v := by
        simp [incidenceList, hi, v]
      rw [hget, hilist]
      exact hincbound
    · have hi8 : 8 ≤ i := Nat.le_of_not_lt hi
      have hz : (rowIncidenceVector T).getD i 0 = 0 := by
        apply List.getD_eq_default
        rw [rowIncidenceVector_length]
        exact hi8
      rw [hz]
      omega
  · have hvec := rowIncidenceVector_rowIndexed_eq_incidenceList F hclique hsizeF
    rw [hvec, incCostVec_eq_incCost]
    have hupper : ∀ i : Fin 8, (B i).card ≤ 5 := fun i => (hsize i).2
    have hincle := incCost_incidenceList_le_block_costs B linear hupper
    have hcosteq : (∑ i : Fin 8, costOf (B i).card) =
        ∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [costOf_eq_pair_cost_of_size (hsize i).1 (hsize i).2]
    change incCost (incidenceList (pointCliqueCover B)) ≤ 23
    omega

#print axioms rowCompletion_root_pointCliqueCover

/-- Positive scan arithmetic for the geometric point-clique cover, rewritten to the semantic
incidence profile. -/
theorem positiveTree_pointCliqueCover_arithmetic
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23) :
    22 ≤ incCostVec (incidenceList (pointCliqueCover B)) ∧
      incSupportVec (pointCliqueCover B).card (incidenceList (pointCliqueCover B)) ≤ 11 := by
  let F := pointCliqueCover B
  have hclique : ∀ C ∈ F, IsOrder8Clique C := pointCliqueCover_all_clique B adj_iff
  have hsizeF : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5 := pointCliqueCover_sizes B adj_iff
  have hcomp := rowCompletion_root_pointCliqueCover B linear adj_iff hsize hpaircost
  have hscan := positiveTree_sound (pointCliqueCover B).card
    (rowIncidenceVector (rowIndexedFamily (pointCliqueCover B)))
    (rowIndexedFamily (pointCliqueCover B)) hcomp
  have hvec := rowIncidenceVector_rowIndexed_eq_incidenceList F hclique hsizeF
  dsimp [F] at hvec
  rwa [hvec] at hscan

#print axioms positiveTree_pointCliqueCover_arithmetic

/-- Final lowclique geometric contradiction from the positive exact-cover scan.  This is the
positive-scan replacement for the six-way scalar exceptional arithmetic route. -/
theorem no_pointCliqueCover_of_exact_support_positive_scan
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (corePoints B).card = 12 ∨ (corePoints B).card = 13) :
    False := by
  have harith := positiveTree_pointCliqueCover_arithmetic B linear adj_iff hsize hpaircost
  exact false_of_core_support12or13_positive_leaf B linear hsize hpaircost
    harith.1 harith.2 hsupport

#print axioms no_pointCliqueCover_of_exact_support_positive_scan

/-- Lower-size-only form of the positive-scan exact-support obstruction. -/
theorem no_pointCliqueCover_of_exact_support_positive_scan_lower
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hlarge : ∀ i : Fin 8, 3 ≤ (B i).card)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (corePoints B).card = 12 ∨ (corePoints B).card = 13) :
    False := by
  have hbudget : (∑ i : Fin 8,
      E19Order8LargeBlockCost.actualPairCost ((B i).card)) ≤ 23 := by
    simpa [E19Order8LargeBlockCost.actualPairCost] using hpaircost
  have hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5 := by
    intro i
    exact ⟨hlarge i,
      E19Order8LargeBlockCost.block_card_le_five_of_cost23 B hlarge hbudget i⟩
  exact no_pointCliqueCover_of_exact_support_positive_scan B linear adj_iff hsize hpaircost hsupport

#print axioms no_pointCliqueCover_of_exact_support_positive_scan_lower

end PositiveScan
end Order8BitDFS
