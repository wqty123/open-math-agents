import Order8ScalarKernelCert
import Order8CandidateReindexing

/-!
# Scalar-weight reflection for order-8 candidate rows

The scalar kernel weights depend only on the executable nine-way shape index.  This file
reflects that table fact row-by-row and through the semantic clique reindexing interface.
-/

namespace Order8ScalarWeightReflection

open Order8BitDFS

/-- Weight assigned to one of the nine executable shape types. -/
def scalarWeightOfShapeIndex (k : Nat) : Nat :=
  ScalarTreeScan.scalarWeights.getD k 0

/-- Kernel-checked row-by-row alignment between scalar row weights and executable shape indices. -/
theorem candScalarShape_rows_eq_weight_shapeIndex_compute :
    (List.range 79).all (fun r =>
      ScalarTreeScan.candScalarShape.getD r 0 ==
        scalarWeightOfShapeIndex (shapeIndexOf (candVertices.getD r 0))) = true := by
  decide +kernel

theorem candScalarShape_row_eq_weight_shapeIndex (r : Fin 79) :
    ScalarTreeScan.candScalarShape.getD r.val 0 =
      scalarWeightOfShapeIndex (shapeIndexOf (candVertices.getD r.val 0)) := by
  have hall := (List.all_eq_true.mp candScalarShape_rows_eq_weight_shapeIndex_compute) r.val
    (List.mem_range.mpr r.isLt)
  exact beq_iff_eq.mp hall

/-- Scalar-weight reflection through the canonical row assigned to a semantic clique. -/
theorem rowOfClique_scalarShape_eq_weight_shapeIndex
    (C : Finset (Fin 8))
    (hcard2 : 2 ≤ C.card) (hcard5 : C.card ≤ 5)
    (hclique : isCliqueMask (vertexMaskOfFinset C) = true) :
    ScalarTreeScan.candScalarShape.getD
        (rowOfClique C hcard2 hcard5 hclique).val 0 =
      scalarWeightOfShapeIndex (shapeIndexOf (vertexMaskOfFinset C)) := by
  have hrow := candScalarShape_row_eq_weight_shapeIndex
    (rowOfClique C hcard2 hcard5 hclique)
  have hspec := rowOfClique_spec C hcard2 hcard5 hclique
  rw [hspec.1] at hrow
  exact hrow

#print axioms candScalarShape_rows_eq_weight_shapeIndex_compute
#print axioms candScalarShape_row_eq_weight_shapeIndex
#print axioms rowOfClique_scalarShape_eq_weight_shapeIndex

end Order8ScalarWeightReflection
