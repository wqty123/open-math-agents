import Order8ShapeReindexing
import Order8ScalarWeightReflection

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Scalar shape reindexing for the order-8 exact-cover certificate

This is the scalar analogue of packed shape reindexing.  It proves that the scalar row-weight
sum over a geometric exact-cover image is the fiber-weighted count polynomial, and instantiates
that polynomial at the six exceptional count vectors.
-/

namespace Order8BitDFS
open E19Order8CoverCounting
open Order8ScalarWeightReflection

/-- The scalar row weight assigned to a semantic clique depends only on its shape index. -/
theorem rowOfCliqueTotal_scalarShape_eq_weight (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) :
    ScalarTreeScan.candScalarShape.getD (rowOfCliqueTotal C).val 0 =
      scalarWeightOfShapeIndex (shapeIndexOfClique C) := by
  rw [rowOfCliqueTotal_eq_rowOfClique C hcard2 hcard5 hclique]
  rw [rowOfClique_scalarShape_eq_weight_shapeIndex C hcard2 hcard5 hclique]
  unfold shapeIndexOfClique
  rw [← shapeIndexOf_vertexMask_eq_shapeIndexOfKey C]

/-- Scalar weights are fiber-additive over the nine executable shape indices. -/
theorem sum_scalar_weights_eq_fiber_weighted
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ C ∈ F, scalarWeightOfShapeIndex (shapeIndexOfClique C) =
      ∑ i ∈ Finset.range 9, shapeIndexCount F i * scalarWeightOfShapeIndex i := by
  have hmaps : ∀ C ∈ F, shapeIndexOfClique C ∈ Finset.range 9 := by
    intro C hC
    rw [Finset.mem_range]
    exact shapeIndexOfClique_lt_nine_of_valid C (hclique C hC) (hsize C hC)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := Finset.range 9) (g := shapeIndexOfClique) hmaps
    (fun C => scalarWeightOfShapeIndex (shapeIndexOfClique C))
  calc
    ∑ C ∈ F, scalarWeightOfShapeIndex (shapeIndexOfClique C)
        = ∑ i ∈ Finset.range 9,
            ∑ C ∈ F with shapeIndexOfClique C = i,
              scalarWeightOfShapeIndex (shapeIndexOfClique C) := hfib.symm
    _ = ∑ i ∈ Finset.range 9, shapeIndexCount F i * scalarWeightOfShapeIndex i := by
      apply Finset.sum_congr rfl
      intro i hi
      unfold shapeIndexCount shapeIndexFiber
      exact Finset.sum_const_nat (fun C hC => by
        rw [(Finset.mem_filter.mp hC).2])

#print axioms sum_scalar_weights_eq_fiber_weighted

end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting
open Order8ScalarWeightReflection

/-- Scalar row-weight sum over the row-indexed geometric cover, in fiber form. -/
theorem rowIndexed_scalar_weight_sum_eq_fiber_weighted
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 =
      ∑ i ∈ Finset.range 9, shapeIndexCount F i * scalarWeightOfShapeIndex i := by
  rw [sum_rowIndexedFamily F hclique hsize
    (fun r => ScalarTreeScan.candScalarShape.getD r.val 0)]
  calc
    ∑ C ∈ F, ScalarTreeScan.candScalarShape.getD (rowOfCliqueTotal C).val 0
        = ∑ C ∈ F, scalarWeightOfShapeIndex (shapeIndexOfClique C) := by
          apply Finset.sum_congr rfl
          intro C hC
          have hclC : isCliqueMask (vertexMaskOfFinset C) = true :=
            (isCliqueMask_vertexMask_iff_isOrder8Clique C).mpr (hclique C hC)
          exact rowOfCliqueTotal_scalarShape_eq_weight C (hsize C hC).1 (hsize C hC).2 hclC
    _ = ∑ i ∈ Finset.range 9, shapeIndexCount F i * scalarWeightOfShapeIndex i :=
      sum_scalar_weights_eq_fiber_weighted F hclique hsize

/-- Explicit scalar weighted count polynomial. -/
theorem fiber_weighted_scalar_sum_eq_count_polynomial
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (∑ i ∈ Finset.range 9, shapeIndexCount F i * scalarWeightOfShapeIndex i) =
      8128306 * countAA F + 17 * countAB F + 148 * countBB F +
      3890452 * countAAB F + 7586 * countABB F + 120227 * countBBB F +
      589 * countAABB F + 2 * countABBB F + 9 * countAABBB F := by
  rw [sum_range9_eq_explicit]
  rw [shapeIndexCount_zero_eq_countAA F hclique hsize,
    shapeIndexCount_one_eq_countAB F hclique hsize,
    shapeIndexCount_two_eq_countBB F hclique hsize,
    shapeIndexCount_three_eq_countAAB F hclique hsize,
    shapeIndexCount_four_eq_countABB F hclique hsize,
    shapeIndexCount_five_eq_countBBB F hclique hsize,
    shapeIndexCount_six_eq_countAABB F hclique hsize,
    shapeIndexCount_seven_eq_countABBB F hclique hsize,
    shapeIndexCount_eight_eq_countAABBB F hclique hsize]
  simp [scalarWeightOfShapeIndex, ScalarTreeScan.scalarWeights]
  ring

/-- Scalar row-weight sum over the row-indexed geometric cover, as a count polynomial. -/
theorem rowIndexed_scalar_weight_sum_eq_count_polynomial
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 =
      8128306 * countAA F + 17 * countAB F + 148 * countBB F +
      3890452 * countAAB F + 7586 * countABB F + 120227 * countBBB F +
      589 * countAABB F + 2 * countABBB F + 9 * countAABBB F := by
  rw [rowIndexed_scalar_weight_sum_eq_fiber_weighted F hclique hsize]
  exact fiber_weighted_scalar_sum_eq_count_polynomial F hclique hsize

#print axioms rowIndexed_scalar_weight_sum_eq_count_polynomial

end Order8BitDFS

namespace Order8BitDFS
open E19Order8CoverCounting

/-- Target instantiation for exceptional vector 0. -/
theorem rowIndexed_scalar_weight_sum_eq_target0
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1)
    (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 =
      ScalarTreeScan.scalarTarget0 := by
  rw [rowIndexed_scalar_weight_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide

/-- Target instantiation for exceptional vector 1. -/
theorem rowIndexed_scalar_weight_sum_eq_target1
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1) :
    ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 =
      ScalarTreeScan.scalarTarget1 := by
  rw [rowIndexed_scalar_weight_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide

/-- Target instantiation for exceptional vector 2. -/
theorem rowIndexed_scalar_weight_sum_eq_target2
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 =
      ScalarTreeScan.scalarTarget2 := by
  rw [rowIndexed_scalar_weight_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide

/-- Target instantiation for exceptional vector 3. -/
theorem rowIndexed_scalar_weight_sum_eq_target3
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 =
      ScalarTreeScan.scalarTarget3 := by
  rw [rowIndexed_scalar_weight_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide

/-- Target instantiation for exceptional vector 4. -/
theorem rowIndexed_scalar_weight_sum_eq_target4
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0)
    (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1) :
    ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 =
      ScalarTreeScan.scalarTarget4 := by
  rw [rowIndexed_scalar_weight_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide

/-- Target instantiation for exceptional vector 5. -/
theorem rowIndexed_scalar_weight_sum_eq_target5
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0)
    (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 =
      ScalarTreeScan.scalarTarget5 := by
  rw [rowIndexed_scalar_weight_sum_eq_count_polynomial F hclique hsize]
  rw [haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb]
  decide

#print axioms rowIndexed_scalar_weight_sum_eq_target0
#print axioms rowIndexed_scalar_weight_sum_eq_target1
#print axioms rowIndexed_scalar_weight_sum_eq_target2
#print axioms rowIndexed_scalar_weight_sum_eq_target3
#print axioms rowIndexed_scalar_weight_sum_eq_target4
#print axioms rowIndexed_scalar_weight_sum_eq_target5

end Order8BitDFS
