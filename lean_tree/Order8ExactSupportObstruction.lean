import Order8CompletionIntegration
import Order8ExactSupportBridge

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace Order8BitDFS
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8ArithmeticGlue
open ExactCoverTreeReflection
open Order8SemanticReflection

/-- End-to-end order-8 lowclique obstruction using the actual exact-support constraint.
Unlike the earlier incidence-minimal support filter, this uses only support exactly 12 or 13,
the geometric block-size budget, linearity, and adjacency alignment. -/
theorem no_pointCliqueCover_of_exact_support
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (E19Order8CoverCounting.corePoints B).card = 12 ∨
      (E19Order8CoverCounting.corePoints B).card = 13) : False := by
  let F := pointCliqueCover B
  have hcover : ExactCover graphEdges F := pointCliqueCover_exactCover B linear adj_iff
  have hclique : ∀ C ∈ F, IsOrder8Clique C := pointCliqueCover_all_clique B adj_iff
  have hsizeF : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5 := pointCliqueCover_sizes B adj_iff
  have hpermvec :=
    E19Order8GeometricProfile.permitsExactSupportArithmetic_shapeVector_of_geometry B
      linear adj_iff hsize hpaircost hsupport
  have hperm : E19Order8CoverCounting.Aggregate.permitsExactSupportArithmetic
      [countAA F, countAB F, countBB F, countAAB F, countABB F, countBBB F,
       countAABB F, countABBB F, countAABBB F] = true := by
    simpa [F, shapeVector] using hpermvec
  have heq := pointCliqueCover_shape_count_equations B linear adj_iff
  have hmemlist :=
    E19Order8CoverCounting.Aggregate.exceptional_aggregate_complete_of_exactsupport
      (countAA F) (countAB F) (countBB F) (countAAB F) (countABB F) (countBBB F)
      (countAABB F) (countABBB F) (countAABBB F)
      heq.1 heq.2.1 heq.2.2 hperm
  have hmem : shapeVector F ∈ E19Order8CoverCounting.Aggregate.exceptionalData := by
    simpa [shapeVector] using hmemlist
  have hbnd : ∀ x ∈ incidenceList F, x ≤ 5 := by
    simpa [F] using E19Order8GeometricProfile.incidenceList_le_five_of_block_sizes B linear
      (fun i => (hsize i).2)
  have hcost : incCost (incidenceList F) ≤ 23 := by
    simpa [F] using E19Order8GeometricProfile.incCost_le23_of_pair_cost_budget B linear hsize hpaircost
  have hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5 := by
    intro v
    apply hbnd
    simp [incidenceList]
  exact no_rowIndexed_completion_of_exceptional F hcover hclique hsizeF hmem hinc hcost

#print axioms no_pointCliqueCover_of_exact_support
end Order8BitDFS
