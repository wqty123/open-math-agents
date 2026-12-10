import Order8ShapeReindexing
import Mathlib.Tactic.IntervalCases

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Shape exactness for exceptional order-8 targets

This file completes the coordinatewise shape obligations of the strengthened exact-cover
`Completion`: digits 0..8 are the semantic shape-fiber counts, while digits 9 and above vanish.
-/

namespace Order8BitDFS
open E19Order8CoverCounting
open ExactCoverTreeReflection

theorem shapeIndexOf_le_eight (vm : Nat) : shapeIndexOf vm ≤ 8 := by
  simp only [shapeIndexOf]
  split_ifs <;> omega

theorem shapeAddOf_lt_pow16_nine (vm : Nat) : shapeAddOf vm < 16^9 := by
  unfold shapeAddOf
  rw [Nat.one_shiftLeft]
  have hi : shapeIndexOf vm ≤ 8 := shapeIndexOf_le_eight vm
  have hp := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.mul_le_mul_left 4 hi)
  calc
    2 ^ (4 * shapeIndexOf vm) ≤ 2^(4*8) := hp
    _ < 16^9 := by decide

theorem anib_eq_zero_of_lt_pow16 {x i : Nat} (h : x < 16^i) :
    anib x i = 0 := by
  unfold anib
  have hd : x / 16^i = 0 := by
    rw [Nat.div_eq_zero_iff]
    right
    exact h
  rw [hd]

theorem shapeAddOf_anib_eq_zero_of_nine_le (vm : Nat) {i : Nat} (hi : 9 ≤ i) :
    anib (shapeAddOf vm) i = 0 := by
  apply anib_eq_zero_of_lt_pow16
  have hp : 16^9 ≤ 16^i := Nat.pow_le_pow_right (by decide : 16 > 0) hi
  exact lt_of_lt_of_le (shapeAddOf_lt_pow16_nine vm) hp

def shapeCountVec (F : Finset (Finset (Fin 8))) (k : Nat) : Nat :=
  if k = 0 then countAA F else
  if k = 1 then countAB F else
  if k = 2 then countBB F else
  if k = 3 then countAAB F else
  if k = 4 then countABB F else
  if k = 5 then countBBB F else
  if k = 6 then countAABB F else
  if k = 7 then countABBB F else countAABBB F

theorem shapeIndexCount_eq_shapeCountVec
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) (k : Fin 9) :
    shapeIndexCount F k.val = shapeCountVec F k.val := by
  fin_cases k
  · exact shapeIndexCount_zero_eq_countAA F hclique hsize
  · exact shapeIndexCount_one_eq_countAB F hclique hsize
  · exact shapeIndexCount_two_eq_countBB F hclique hsize
  · exact shapeIndexCount_three_eq_countAAB F hclique hsize
  · exact shapeIndexCount_four_eq_countABB F hclique hsize
  · exact shapeIndexCount_five_eq_countBBB F hclique hsize
  · exact shapeIndexCount_six_eq_countAABB F hclique hsize
  · exact shapeIndexCount_seven_eq_countABBB F hclique hsize
  · exact shapeIndexCount_eight_eq_countAABBB F hclique hsize

theorem rowIndexed_shape_digit_sum_eq_zero_of_nine_le
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    {i : Nat} (hi : 9 ≤ i) :
    (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) i) = 0 := by
  rw [sum_rowIndexedFamily F hclique hsize (fun r => anib (candShapeAdd.getD r.val 0) i)]
  apply Finset.sum_eq_zero
  intro C hC
  have hclC : isCliqueMask (vertexMaskOfFinset C) = true :=
    (isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr (hclique C hC)
  rw [rowOfCliqueTotal_eq_rowOfClique C (hsize C hC).1 (hsize C hC).2 hclC]
  have hspec := rowOfClique_spec C (hsize C hC).1 (hsize C hC).2 hclC
  rw [hspec.2.2.2]
  exact shapeAddOf_anib_eq_zero_of_nine_le (vertexMaskOfFinset C) hi


theorem shapeCountVec_eq_target0_digit
    (F : Finset (Finset (Fin 8)))
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (k : Fin 9) :
    shapeCountVec F k.val = anib TreeScan.target0 k.val := by
  fin_cases k <;> simp [shapeCountVec, haa, hab, hbb, haab, habb, hbbb, haabb, habbb, haabbb, TreeScan.target0, anib]

theorem target0_anib_eq_zero_of_nine_le {i : Nat} (hi : 9 ≤ i) :
    anib TreeScan.target0 i = 0 := by
  apply anib_eq_zero_of_lt_pow16
  have hp : 16^9 ≤ 16^i := Nat.pow_le_pow_right (by decide : 16 > 0) hi
  have ht : TreeScan.target0 < 16^9 := by decide
  exact lt_of_lt_of_le ht hp

theorem rowIndexed_shape_coordinate_exact_target0_fin
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (k : Fin 9) :
    (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) k.val) =
      anib TreeScan.target0 k.val := by
  rw [rowIndexed_shape_digit_sum_eq_count F hclique hsize k]
  rw [shapeIndexCount_eq_shapeCountVec F hclique hsize k]
  exact shapeCountVec_eq_target0_digit F haa hab hbb haab habb hbbb haabb habbb haabbb k

theorem rowIndexed_shape_coordinate_exact_target0
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (i : Nat) :
    anib 0 i + (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) i) =
      anib TreeScan.target0 i := by
  by_cases hi : i < 9
  · let k : Fin 9 := ⟨i,hi⟩
    have hfin := rowIndexed_shape_coordinate_exact_target0_fin F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb k
    have hzero : anib 0 i = 0 := by simp [anib]
    rw [hzero, zero_add]
    simpa [k] using hfin
  · have hi9 : 9 ≤ i := Nat.le_of_not_lt hi
    rw [rowIndexed_shape_digit_sum_eq_zero_of_nine_le F hclique hsize hi9]
    rw [target0_anib_eq_zero_of_nine_le hi9]
    simp [anib]


theorem shapeCountVec_eq_target1_digit
    (F : Finset (Finset (Fin 8)))
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (k : Fin 9) :
    shapeCountVec F k.val = anib TreeScan.target1 k.val := by
  fin_cases k <;> simp [shapeCountVec, haa, hab, hbb, haab, habb, hbbb, haabb, habbb, haabbb, TreeScan.target1, anib]

theorem target1_anib_eq_zero_of_nine_le {i : Nat} (hi : 9 ≤ i) :
    anib TreeScan.target1 i = 0 := by
  apply anib_eq_zero_of_lt_pow16
  have hp : 16^9 ≤ 16^i := Nat.pow_le_pow_right (by decide : 16 > 0) hi
  have ht : TreeScan.target1 < 16^9 := by decide
  exact lt_of_lt_of_le ht hp

theorem rowIndexed_shape_coordinate_exact_target1_fin
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (k : Fin 9) :
    (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) k.val) =
      anib TreeScan.target1 k.val := by
  rw [rowIndexed_shape_digit_sum_eq_count F hclique hsize k]
  rw [shapeIndexCount_eq_shapeCountVec F hclique hsize k]
  exact shapeCountVec_eq_target1_digit F haa hab hbb haab habb hbbb haabb habbb haabbb k

theorem rowIndexed_shape_coordinate_exact_target1
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (i : Nat) :
    anib 0 i + (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) i) =
      anib TreeScan.target1 i := by
  by_cases hi : i < 9
  · let k : Fin 9 := ⟨i,hi⟩
    have hfin := rowIndexed_shape_coordinate_exact_target1_fin F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb k
    have hzero : anib 0 i = 0 := by simp [anib]
    rw [hzero, zero_add]
    simpa [k] using hfin
  · have hi9 : 9 ≤ i := Nat.le_of_not_lt hi
    rw [rowIndexed_shape_digit_sum_eq_zero_of_nine_le F hclique hsize hi9]
    rw [target1_anib_eq_zero_of_nine_le hi9]
    simp [anib]


theorem shapeCountVec_eq_target2_digit
    (F : Finset (Finset (Fin 8)))
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (k : Fin 9) :
    shapeCountVec F k.val = anib TreeScan.target2 k.val := by
  fin_cases k <;> simp [shapeCountVec, haa, hab, hbb, haab, habb, hbbb, haabb, habbb, haabbb, TreeScan.target2, anib]

theorem target2_anib_eq_zero_of_nine_le {i : Nat} (hi : 9 ≤ i) :
    anib TreeScan.target2 i = 0 := by
  apply anib_eq_zero_of_lt_pow16
  have hp : 16^9 ≤ 16^i := Nat.pow_le_pow_right (by decide : 16 > 0) hi
  have ht : TreeScan.target2 < 16^9 := by decide
  exact lt_of_lt_of_le ht hp

theorem rowIndexed_shape_coordinate_exact_target2_fin
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (k : Fin 9) :
    (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) k.val) =
      anib TreeScan.target2 k.val := by
  rw [rowIndexed_shape_digit_sum_eq_count F hclique hsize k]
  rw [shapeIndexCount_eq_shapeCountVec F hclique hsize k]
  exact shapeCountVec_eq_target2_digit F haa hab hbb haab habb hbbb haabb habbb haabbb k

theorem rowIndexed_shape_coordinate_exact_target2
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (i : Nat) :
    anib 0 i + (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) i) =
      anib TreeScan.target2 i := by
  by_cases hi : i < 9
  · let k : Fin 9 := ⟨i,hi⟩
    have hfin := rowIndexed_shape_coordinate_exact_target2_fin F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb k
    have hzero : anib 0 i = 0 := by simp [anib]
    rw [hzero, zero_add]
    simpa [k] using hfin
  · have hi9 : 9 ≤ i := Nat.le_of_not_lt hi
    rw [rowIndexed_shape_digit_sum_eq_zero_of_nine_le F hclique hsize hi9]
    rw [target2_anib_eq_zero_of_nine_le hi9]
    simp [anib]


theorem shapeCountVec_eq_target3_digit
    (F : Finset (Finset (Fin 8)))
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (k : Fin 9) :
    shapeCountVec F k.val = anib TreeScan.target3 k.val := by
  fin_cases k <;> simp [shapeCountVec, haa, hab, hbb, haab, habb, hbbb, haabb, habbb, haabbb, TreeScan.target3, anib]

theorem target3_anib_eq_zero_of_nine_le {i : Nat} (hi : 9 ≤ i) :
    anib TreeScan.target3 i = 0 := by
  apply anib_eq_zero_of_lt_pow16
  have hp : 16^9 ≤ 16^i := Nat.pow_le_pow_right (by decide : 16 > 0) hi
  have ht : TreeScan.target3 < 16^9 := by decide
  exact lt_of_lt_of_le ht hp

theorem rowIndexed_shape_coordinate_exact_target3_fin
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (k : Fin 9) :
    (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) k.val) =
      anib TreeScan.target3 k.val := by
  rw [rowIndexed_shape_digit_sum_eq_count F hclique hsize k]
  rw [shapeIndexCount_eq_shapeCountVec F hclique hsize k]
  exact shapeCountVec_eq_target3_digit F haa hab hbb haab habb hbbb haabb habbb haabbb k

theorem rowIndexed_shape_coordinate_exact_target3
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (i : Nat) :
    anib 0 i + (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) i) =
      anib TreeScan.target3 i := by
  by_cases hi : i < 9
  · let k : Fin 9 := ⟨i,hi⟩
    have hfin := rowIndexed_shape_coordinate_exact_target3_fin F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb k
    have hzero : anib 0 i = 0 := by simp [anib]
    rw [hzero, zero_add]
    simpa [k] using hfin
  · have hi9 : 9 ≤ i := Nat.le_of_not_lt hi
    rw [rowIndexed_shape_digit_sum_eq_zero_of_nine_le F hclique hsize hi9]
    rw [target3_anib_eq_zero_of_nine_le hi9]
    simp [anib]


theorem shapeCountVec_eq_target4_digit
    (F : Finset (Finset (Fin 8)))
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (k : Fin 9) :
    shapeCountVec F k.val = anib TreeScan.target4 k.val := by
  fin_cases k <;> simp [shapeCountVec, haa, hab, hbb, haab, habb, hbbb, haabb, habbb, haabbb, TreeScan.target4, anib]

theorem target4_anib_eq_zero_of_nine_le {i : Nat} (hi : 9 ≤ i) :
    anib TreeScan.target4 i = 0 := by
  apply anib_eq_zero_of_lt_pow16
  have hp : 16^9 ≤ 16^i := Nat.pow_le_pow_right (by decide : 16 > 0) hi
  have ht : TreeScan.target4 < 16^9 := by decide
  exact lt_of_lt_of_le ht hp

theorem rowIndexed_shape_coordinate_exact_target4_fin
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (k : Fin 9) :
    (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) k.val) =
      anib TreeScan.target4 k.val := by
  rw [rowIndexed_shape_digit_sum_eq_count F hclique hsize k]
  rw [shapeIndexCount_eq_shapeCountVec F hclique hsize k]
  exact shapeCountVec_eq_target4_digit F haa hab hbb haab habb hbbb haabb habbb haabbb k

theorem rowIndexed_shape_coordinate_exact_target4
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (i : Nat) :
    anib 0 i + (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) i) =
      anib TreeScan.target4 i := by
  by_cases hi : i < 9
  · let k : Fin 9 := ⟨i,hi⟩
    have hfin := rowIndexed_shape_coordinate_exact_target4_fin F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb k
    have hzero : anib 0 i = 0 := by simp [anib]
    rw [hzero, zero_add]
    simpa [k] using hfin
  · have hi9 : 9 ≤ i := Nat.le_of_not_lt hi
    rw [rowIndexed_shape_digit_sum_eq_zero_of_nine_le F hclique hsize hi9]
    rw [target4_anib_eq_zero_of_nine_le hi9]
    simp [anib]


theorem shapeCountVec_eq_target5_digit
    (F : Finset (Finset (Fin 8)))
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (k : Fin 9) :
    shapeCountVec F k.val = anib TreeScan.target5 k.val := by
  fin_cases k <;> simp [shapeCountVec, haa, hab, hbb, haab, habb, hbbb, haabb, habbb, haabbb, TreeScan.target5, anib]

theorem target5_anib_eq_zero_of_nine_le {i : Nat} (hi : 9 ≤ i) :
    anib TreeScan.target5 i = 0 := by
  apply anib_eq_zero_of_lt_pow16
  have hp : 16^9 ≤ 16^i := Nat.pow_le_pow_right (by decide : 16 > 0) hi
  have ht : TreeScan.target5 < 16^9 := by decide
  exact lt_of_lt_of_le ht hp

theorem rowIndexed_shape_coordinate_exact_target5_fin
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (k : Fin 9) :
    (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) k.val) =
      anib TreeScan.target5 k.val := by
  rw [rowIndexed_shape_digit_sum_eq_count F hclique hsize k]
  rw [shapeIndexCount_eq_shapeCountVec F hclique hsize k]
  exact shapeCountVec_eq_target5_digit F haa hab hbb haab habb hbbb haabb habbb haabbb k

theorem rowIndexed_shape_coordinate_exact_target5
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (i : Nat) :
    anib 0 i + (∑ r ∈ rowIndexedFamily F, anib (candShapeAdd.getD r.val 0) i) =
      anib TreeScan.target5 i := by
  by_cases hi : i < 9
  · let k : Fin 9 := ⟨i,hi⟩
    have hfin := rowIndexed_shape_coordinate_exact_target5_fin F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb k
    have hzero : anib 0 i = 0 := by simp [anib]
    rw [hzero, zero_add]
    simpa [k] using hfin
  · have hi9 : 9 ≤ i := Nat.le_of_not_lt hi
    rw [rowIndexed_shape_digit_sum_eq_zero_of_nine_le F hclique hsize hi9]
    rw [target5_anib_eq_zero_of_nine_le hi9]
    simp [anib]

#print axioms rowIndexed_shape_coordinate_exact_target0
#print axioms rowIndexed_shape_coordinate_exact_target1
#print axioms rowIndexed_shape_coordinate_exact_target2
#print axioms rowIndexed_shape_coordinate_exact_target3
#print axioms rowIndexed_shape_coordinate_exact_target4
#print axioms rowIndexed_shape_coordinate_exact_target5

end Order8BitDFS
