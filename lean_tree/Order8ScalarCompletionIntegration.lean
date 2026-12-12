import Order8ScalarRecursiveReflection
import Order8ScalarShapeReindexing
import Order8CoverProfileGlue

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

/-!
# Scalar exact-cover completion integration

This file converts a geometrically exact clique cover into a scalar semantic exact-cover
completion.  Compared with the packed integration, no incidence, auxiliary-validity, support,
or digitwise exactness hypotheses are needed.
-/

namespace Order8BitDFS

open E19Order8CoverCounting E19Order8CoverProfileGlue ScalarExactCoverReflection
open Order8ScalarSemanticReflection Order8ScalarRecursiveReflection

/-- Generic scalar completion of the row-indexed geometric cover. -/
theorem rowIndexed_scalar_completion
    (target : Nat) (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hweight : ∑ r ∈ rowIndexedFamily F,
      ScalarTreeScan.candScalarShape.getD r.val 0 = target) :
    Completion (scalarOrder8Problem target) ⟨∅,0⟩ (rowIndexedFamily F) := by
  constructor
  · intro c hc
    simp
  constructor
  · have hp := rowIndexed_pairwise_disjoint_edgeSet F target hcover hclique hsize
    simpa [scalarOrder8Problem, Order8SemanticReflection.order8Problem] using hp
  constructor
  · change ∅ ∪ (rowIndexedFamily F).biUnion (scalarOrder8Problem target).edgeSet = Finset.univ
    rw [Finset.empty_union]
    have hu := rowIndexed_biUnion_edgeSet_eq_univ F target hcover hclique hsize
    simpa [scalarOrder8Problem, Order8SemanticReflection.order8Problem] using hu
  · change 0 + (∑ r ∈ rowIndexedFamily F, (scalarOrder8Problem target).weight r) = target
    rw [zero_add]
    change ∑ r ∈ rowIndexedFamily F, ScalarTreeScan.candScalarShape.getD r.val 0 = target
    exact hweight

#print axioms rowIndexed_scalar_completion

/-- Scalar completion for exceptional vector 0. -/
theorem rowIndexed_scalar_completion_target0
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1)
    (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget0) ⟨∅,0⟩ (rowIndexedFamily F) :=
  rowIndexed_scalar_completion ScalarTreeScan.scalarTarget0 F hcover hclique hsize
    (rowIndexed_scalar_weight_sum_eq_target0 F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb)

theorem no_rowIndexed_scalar_completion_target0
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 1)
    (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) : False :=
  no_completion_scalarTree0 ⟨rowIndexedFamily F,
    rowIndexed_scalar_completion_target0 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb⟩

/-- Scalar completion for exceptional vector 1. -/
theorem rowIndexed_scalar_completion_target1
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1) :
    Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget1) ⟨∅,0⟩ (rowIndexedFamily F) :=
  rowIndexed_scalar_completion ScalarTreeScan.scalarTarget1 F hcover hclique hsize
    (rowIndexed_scalar_weight_sum_eq_target1 F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb)

theorem no_rowIndexed_scalar_completion_target1
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 0) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 4) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1) : False :=
  no_completion_scalarTree1 ⟨rowIndexedFamily F,
    rowIndexed_scalar_completion_target1 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb⟩

/-- Scalar completion for exceptional vector 2. -/
theorem rowIndexed_scalar_completion_target2
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget2) ⟨∅,0⟩ (rowIndexedFamily F) :=
  rowIndexed_scalar_completion ScalarTreeScan.scalarTarget2 F hcover hclique hsize
    (rowIndexed_scalar_weight_sum_eq_target2 F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb)

theorem no_rowIndexed_scalar_completion_target2
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 1) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) : False :=
  no_completion_scalarTree2 ⟨rowIndexedFamily F,
    rowIndexed_scalar_completion_target2 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb⟩

/-- Scalar completion for exceptional vector 3. -/
theorem rowIndexed_scalar_completion_target3
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget3) ⟨∅,0⟩ (rowIndexedFamily F) :=
  rowIndexed_scalar_completion ScalarTreeScan.scalarTarget3 F hcover hclique hsize
    (rowIndexed_scalar_weight_sum_eq_target3 F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb)

theorem no_rowIndexed_scalar_completion_target3
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 1) (hbb : countBB F = 0)
    (haab : countAAB F = 2) (habb : countABB F = 1) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 2) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) : False :=
  no_completion_scalarTree3 ⟨rowIndexedFamily F,
    rowIndexed_scalar_completion_target3 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb⟩

/-- Scalar completion for exceptional vector 4. -/
theorem rowIndexed_scalar_completion_target4
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0)
    (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1) :
    Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget4) ⟨∅,0⟩ (rowIndexedFamily F) :=
  rowIndexed_scalar_completion ScalarTreeScan.scalarTarget4 F hcover hclique hsize
    (rowIndexed_scalar_weight_sum_eq_target4 F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb)

theorem no_rowIndexed_scalar_completion_target4
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 1) (hab : countAB F = 3) (hbb : countBB F = 0)
    (haab : countAAB F = 3) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 0) (habbb : countABBB F = 0) (haabbb : countAABBB F = 1) : False :=
  no_completion_scalarTree4 ⟨rowIndexedFamily F,
    rowIndexed_scalar_completion_target4 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb⟩

/-- Scalar completion for exceptional vector 5. -/
theorem rowIndexed_scalar_completion_target5
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0)
    (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) :
    Completion (scalarOrder8Problem ScalarTreeScan.scalarTarget5) ⟨∅,0⟩ (rowIndexedFamily F) :=
  rowIndexed_scalar_completion ScalarTreeScan.scalarTarget5 F hcover hclique hsize
    (rowIndexed_scalar_weight_sum_eq_target5 F hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb)

theorem no_rowIndexed_scalar_completion_target5
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (haa : countAA F = 2) (hab : countAB F = 3) (hbb : countBB F = 0)
    (haab : countAAB F = 0) (habb : countABB F = 0) (hbbb : countBBB F = 0)
    (haabb : countAABB F = 3) (habbb : countABBB F = 0) (haabbb : countAABBB F = 0) : False :=
  no_completion_scalarTree5 ⟨rowIndexedFamily F,
    rowIndexed_scalar_completion_target5 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb⟩

/-- Unified scalar exceptional-vector exclusion.  No incidence or cost side condition is needed. -/
theorem no_rowIndexed_scalar_completion_of_exceptional
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hmem : shapeVector F ∈ E19Order8CoverCounting.Aggregate.exceptionalData) : False := by
  simp [shapeVector, E19Order8CoverCounting.Aggregate.exceptionalData] at hmem
  rcases hmem with hvec|hvec|hvec|hvec|hvec|hvec
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_scalar_completion_target0 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_scalar_completion_target1 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_scalar_completion_target2 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_scalar_completion_target3 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_scalar_completion_target4 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb
  · obtain ⟨haa,hab,hbb,haab,habb,hbbb,haabb,habbb,haabbb⟩ := hvec
    exact no_rowIndexed_scalar_completion_target5 F hcover hclique hsize
      haa hab hbb haab habb hbbb haabb habbb haabbb

#print axioms rowIndexed_scalar_completion
#print axioms no_rowIndexed_scalar_completion_target0
#print axioms no_rowIndexed_scalar_completion_target1
#print axioms no_rowIndexed_scalar_completion_target2
#print axioms no_rowIndexed_scalar_completion_target3
#print axioms no_rowIndexed_scalar_completion_target4
#print axioms no_rowIndexed_scalar_completion_target5
#print axioms no_rowIndexed_scalar_completion_of_exceptional

end Order8BitDFS
