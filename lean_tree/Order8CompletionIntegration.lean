import Order8IncidenceReindexing
import Order8SemanticInstance

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Completion integration for order-8 row-indexed covers

This file assembles the edge, shape, and incidence reflections into full strengthened
`Completion` instances for each exceptional aggregate target, then contradicts them using the
six certified exact-cover trees.
-/

namespace Order8BitDFS
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8ArithmeticGlue
open ExactCoverTreeReflection
open Order8SemanticReflection


theorem rowIndexed_completion_target0
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) :
    Completion (order8Problem TreeScan.target0) ⟨∅,0,0⟩ (rowIndexedFamily F) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    simp
  · exact rowIndexed_pairwise_disjoint_edgeSet F TreeScan.target0 hcover hclique hsize
  · change ∅ ∪ (rowIndexedFamily F).biUnion (order8Problem TreeScan.target0).edgeSet = Finset.univ
    rw [Finset.empty_union]
    exact rowIndexed_biUnion_edgeSet_eq_univ F TreeScan.target0 hcover hclique hsize
  · change 0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target0).shape r) =
      (order8Problem TreeScan.target0).target
    simp only [order8Problem, Nat.zero_add]
    change ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target0
    exact rowIndexed_shape_sum_eq_target0 F hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb
  · change (order8Problem TreeScan.target0).auxValid
      (0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target0).aux r))
    simp only [order8Problem, Nat.zero_add]
    change incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 23
    exact rowIndexed_auxValid F hclique hsize hinc hcost
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target0).shapeVec r i) =
      (order8Problem TreeScan.target0).targetVec i
    simpa [order8Problem] using
      rowIndexed_shape_coordinate_exact_target0 F hclique hsize
        haa hab hbb haab habb hbbb haabb habbb haabbb i
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target0).auxVec r i) ≤
      (order8Problem TreeScan.target0).auxBound i
    simpa [order8Problem] using
      rowIndexed_aux_coordinate_bound F hclique hsize hinc i

theorem no_rowIndexed_completion_target0
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) : False :=
  no_completion_tree0 ⟨rowIndexedFamily F,
    rowIndexed_completion_target0 F hcover hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost⟩


theorem rowIndexed_completion_target1
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) :
    Completion (order8Problem TreeScan.target1) ⟨∅,0,0⟩ (rowIndexedFamily F) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    simp
  · exact rowIndexed_pairwise_disjoint_edgeSet F TreeScan.target1 hcover hclique hsize
  · change ∅ ∪ (rowIndexedFamily F).biUnion (order8Problem TreeScan.target1).edgeSet = Finset.univ
    rw [Finset.empty_union]
    exact rowIndexed_biUnion_edgeSet_eq_univ F TreeScan.target1 hcover hclique hsize
  · change 0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target1).shape r) =
      (order8Problem TreeScan.target1).target
    simp only [order8Problem, Nat.zero_add]
    change ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target1
    exact rowIndexed_shape_sum_eq_target1 F hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb
  · change (order8Problem TreeScan.target1).auxValid
      (0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target1).aux r))
    simp only [order8Problem, Nat.zero_add]
    change incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 23
    exact rowIndexed_auxValid F hclique hsize hinc hcost
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target1).shapeVec r i) =
      (order8Problem TreeScan.target1).targetVec i
    simpa [order8Problem] using
      rowIndexed_shape_coordinate_exact_target1 F hclique hsize
        haa hab hbb haab habb hbbb haabb habbb haabbb i
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target1).auxVec r i) ≤
      (order8Problem TreeScan.target1).auxBound i
    simpa [order8Problem] using
      rowIndexed_aux_coordinate_bound F hclique hsize hinc i

theorem no_rowIndexed_completion_target1
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) : False :=
  no_completion_tree1 ⟨rowIndexedFamily F,
    rowIndexed_completion_target1 F hcover hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost⟩


theorem rowIndexed_completion_target2
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) :
    Completion (order8Problem TreeScan.target2) ⟨∅,0,0⟩ (rowIndexedFamily F) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    simp
  · exact rowIndexed_pairwise_disjoint_edgeSet F TreeScan.target2 hcover hclique hsize
  · change ∅ ∪ (rowIndexedFamily F).biUnion (order8Problem TreeScan.target2).edgeSet = Finset.univ
    rw [Finset.empty_union]
    exact rowIndexed_biUnion_edgeSet_eq_univ F TreeScan.target2 hcover hclique hsize
  · change 0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target2).shape r) =
      (order8Problem TreeScan.target2).target
    simp only [order8Problem, Nat.zero_add]
    change ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target2
    exact rowIndexed_shape_sum_eq_target2 F hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb
  · change (order8Problem TreeScan.target2).auxValid
      (0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target2).aux r))
    simp only [order8Problem, Nat.zero_add]
    change incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 23
    exact rowIndexed_auxValid F hclique hsize hinc hcost
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target2).shapeVec r i) =
      (order8Problem TreeScan.target2).targetVec i
    simpa [order8Problem] using
      rowIndexed_shape_coordinate_exact_target2 F hclique hsize
        haa hab hbb haab habb hbbb haabb habbb haabbb i
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target2).auxVec r i) ≤
      (order8Problem TreeScan.target2).auxBound i
    simpa [order8Problem] using
      rowIndexed_aux_coordinate_bound F hclique hsize hinc i

theorem no_rowIndexed_completion_target2
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) : False :=
  no_completion_tree2 ⟨rowIndexedFamily F,
    rowIndexed_completion_target2 F hcover hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost⟩


theorem rowIndexed_completion_target3
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) :
    Completion (order8Problem TreeScan.target3) ⟨∅,0,0⟩ (rowIndexedFamily F) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    simp
  · exact rowIndexed_pairwise_disjoint_edgeSet F TreeScan.target3 hcover hclique hsize
  · change ∅ ∪ (rowIndexedFamily F).biUnion (order8Problem TreeScan.target3).edgeSet = Finset.univ
    rw [Finset.empty_union]
    exact rowIndexed_biUnion_edgeSet_eq_univ F TreeScan.target3 hcover hclique hsize
  · change 0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target3).shape r) =
      (order8Problem TreeScan.target3).target
    simp only [order8Problem, Nat.zero_add]
    change ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target3
    exact rowIndexed_shape_sum_eq_target3 F hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb
  · change (order8Problem TreeScan.target3).auxValid
      (0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target3).aux r))
    simp only [order8Problem, Nat.zero_add]
    change incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 23
    exact rowIndexed_auxValid F hclique hsize hinc hcost
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target3).shapeVec r i) =
      (order8Problem TreeScan.target3).targetVec i
    simpa [order8Problem] using
      rowIndexed_shape_coordinate_exact_target3 F hclique hsize
        haa hab hbb haab habb hbbb haabb habbb haabbb i
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target3).auxVec r i) ≤
      (order8Problem TreeScan.target3).auxBound i
    simpa [order8Problem] using
      rowIndexed_aux_coordinate_bound F hclique hsize hinc i

theorem no_rowIndexed_completion_target3
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0) (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0) (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) : False :=
  no_completion_tree3 ⟨rowIndexedFamily F,
    rowIndexed_completion_target3 F hcover hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost⟩


theorem rowIndexed_completion_target4
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) :
    Completion (order8Problem TreeScan.target4) ⟨∅,0,0⟩ (rowIndexedFamily F) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    simp
  · exact rowIndexed_pairwise_disjoint_edgeSet F TreeScan.target4 hcover hclique hsize
  · change ∅ ∪ (rowIndexedFamily F).biUnion (order8Problem TreeScan.target4).edgeSet = Finset.univ
    rw [Finset.empty_union]
    exact rowIndexed_biUnion_edgeSet_eq_univ F TreeScan.target4 hcover hclique hsize
  · change 0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target4).shape r) =
      (order8Problem TreeScan.target4).target
    simp only [order8Problem, Nat.zero_add]
    change ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target4
    exact rowIndexed_shape_sum_eq_target4 F hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb
  · change (order8Problem TreeScan.target4).auxValid
      (0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target4).aux r))
    simp only [order8Problem, Nat.zero_add]
    change incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 23
    exact rowIndexed_auxValid F hclique hsize hinc hcost
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target4).shapeVec r i) =
      (order8Problem TreeScan.target4).targetVec i
    simpa [order8Problem] using
      rowIndexed_shape_coordinate_exact_target4 F hclique hsize
        haa hab hbb haab habb hbbb haabb habbb haabbb i
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target4).auxVec r i) ≤
      (order8Problem TreeScan.target4).auxBound i
    simpa [order8Problem] using
      rowIndexed_aux_coordinate_bound F hclique hsize hinc i

theorem no_rowIndexed_completion_target4
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) : False :=
  no_completion_tree4 ⟨rowIndexedFamily F,
    rowIndexed_completion_target4 F hcover hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost⟩


theorem rowIndexed_completion_target5
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) :
    Completion (order8Problem TreeScan.target5) ⟨∅,0,0⟩ (rowIndexedFamily F) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    simp
  · exact rowIndexed_pairwise_disjoint_edgeSet F TreeScan.target5 hcover hclique hsize
  · change ∅ ∪ (rowIndexedFamily F).biUnion (order8Problem TreeScan.target5).edgeSet = Finset.univ
    rw [Finset.empty_union]
    exact rowIndexed_biUnion_edgeSet_eq_univ F TreeScan.target5 hcover hclique hsize
  · change 0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target5).shape r) =
      (order8Problem TreeScan.target5).target
    simp only [order8Problem, Nat.zero_add]
    change ∑ r ∈ rowIndexedFamily F, candShapeAdd.getD r.val 0 = TreeScan.target5
    exact rowIndexed_shape_sum_eq_target5 F hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb
  · change (order8Problem TreeScan.target5).auxValid
      (0 + (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target5).aux r))
    simp only [order8Problem, Nat.zero_add]
    change incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 23
    exact rowIndexed_auxValid F hclique hsize hinc hcost
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target5).shapeVec r i) =
      (order8Problem TreeScan.target5).targetVec i
    simpa [order8Problem] using
      rowIndexed_shape_coordinate_exact_target5 F hclique hsize
        haa hab hbb haab habb hbbb haabb habbb haabbb i
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, (order8Problem TreeScan.target5).auxVec r i) ≤
      (order8Problem TreeScan.target5).auxBound i
    simpa [order8Problem] using
      rowIndexed_aux_coordinate_bound F hclique hsize hinc i

theorem no_rowIndexed_completion_target5
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0) (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0) (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) : False :=
  no_completion_tree5 ⟨rowIndexedFamily F,
    rowIndexed_completion_target5 F hcover hclique hsize haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost⟩


/-- Unified exceptional-vector exclusion: any geometrically reindexed exact cover whose shape
vector is one of the six exceptional aggregate vectors is impossible. -/
theorem no_rowIndexed_completion_of_exceptional
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hmem : shapeVector F ∈ E19Order8CoverCounting.Aggregate.exceptionalData)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23) : False := by
  simp [shapeVector, E19Order8CoverCounting.Aggregate.exceptionalData] at hmem
  rcases hmem with hvec|hvec|hvec|hvec|hvec|hvec
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_completion_target0 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_completion_target1 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_completion_target2 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_completion_target3 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_completion_target4 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_completion_target5 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb hinc hcost

#print axioms no_rowIndexed_completion_of_exceptional

#print axioms rowIndexed_completion_target0
#print axioms rowIndexed_completion_target1
#print axioms rowIndexed_completion_target2
#print axioms rowIndexed_completion_target3
#print axioms rowIndexed_completion_target4
#print axioms rowIndexed_completion_target5
#print axioms no_rowIndexed_completion_target0
#print axioms no_rowIndexed_completion_target1
#print axioms no_rowIndexed_completion_target2
#print axioms no_rowIndexed_completion_target3
#print axioms no_rowIndexed_completion_target4
#print axioms no_rowIndexed_completion_target5

end Order8BitDFS
