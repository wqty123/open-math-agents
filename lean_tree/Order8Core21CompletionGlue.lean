import Order8RawMinSemantic
import Order8IncidenceReindexing

/-!
# Geometric completion glue for the order-8 cost-21 scan

This file constructs a semantic `core21Problem` completion from any row-indexable exact cover
whose incidence cost is at most 21.  It is the geometric input needed by the `m≥9` branch: an
extra large block forces exactly this stricter cost cap.
-/

namespace Order8RawMinSemantic

open Order8BitDFS E19Order8CoverCounting E19Order8CoverProfileGlue E19Order8ArithmeticGlue ExactCoverTreeReflection Order8SemanticReflection

/-- Cost-21 analogue of the compiled row-indexed auxiliary validity lemma. -/
theorem rowIndexed_auxValid21
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 21) :
    incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 21 := by
  constructor
  · exact rowIndexed_aux_incOk F hclique hsize hinc
  · rw [rowIndexed_aux_lcost_eq_incCost F hclique hsize hinc]
    exact hcost

/-- Any geometric exact cover with incidence cap and cost cap 21 yields a semantic completion
of the unshaped core21 exact-cover problem. -/
theorem rowIndexed_completion_core21
    (F : Finset (Finset (Fin 8)))
    (hcover : ExactCover graphEdges F)
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hinc : ∀ v : Fin 8, incidenceAt F v ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 21) :
    Completion core21Problem ⟨∅,0,0⟩ (rowIndexedFamily F) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro c hc
    simp
  · change ∀ c ∈ rowIndexedFamily F, ∀ d ∈ rowIndexedFamily F, c ≠ d →
      Disjoint (core21Problem.edgeSet c) (core21Problem.edgeSet d)
    exact rowIndexed_pairwise_disjoint_edgeSet F TreeScan.target0 hcover hclique hsize
  · change ∅ ∪ (rowIndexedFamily F).biUnion core21Problem.edgeSet = Finset.univ
    rw [Finset.empty_union]
    exact rowIndexed_biUnion_edgeSet_eq_univ F TreeScan.target0 hcover hclique hsize
  · change 0 + (∑ r ∈ rowIndexedFamily F, core21Problem.shape r) = core21Problem.target
    simp [core21Problem]
  · change core21Problem.auxValid
      (0 + (∑ r ∈ rowIndexedFamily F, core21Problem.aux r))
    simp only [core21Problem, Nat.zero_add]
    change incOk (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) = true ∧
      lcost (∑ r ∈ rowIndexedFamily F, candIncAdd.getD r.val 0) ≤ 21
    exact rowIndexed_auxValid21 F hclique hsize hinc hcost
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, core21Problem.shapeVec r i) =
      core21Problem.targetVec i
    simp [core21Problem, anib]
  · intro i
    change anib 0 i +
        (∑ r ∈ rowIndexedFamily F, core21Problem.auxVec r i) ≤
      core21Problem.auxBound i
    simpa [core21Problem] using
      rowIndexed_aux_coordinate_bound F hclique hsize hinc i

#print axioms rowIndexed_completion_core21

end Order8RawMinSemantic
