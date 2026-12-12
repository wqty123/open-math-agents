import E19FournierExtracted
import HighPairFournierReduction

/-!
Concrete instantiation of the low-matching/Fournier r2 reduction using the standalone
copy of the already-merged Fournier edge-coloring theorem.
-/

namespace HighPairFournierConcrete

open HighPairFournierReduction
open HighPairListEdgeColorReduction
open HighPairEdgeColorReduction
open Order8LowcliqueOMAAdapter
open E19Fournier

/-- The merged Fournier theorem, specialized to thirteen vertices and eight high colors. -/
theorem fournierEdgeColoring8 : FournierEdgeColoringTheorem := by
  intro E h2 hdeg hforest
  exact fournier_edge_coloring E 8 h2 hdeg hforest

/-- Low matching certificates plus the residual Fournier invariant yield the exact
pair-edge list coloring required by the r2 endpoint. -/
theorem pairListColoring_of_lowMatching
    (L : Finset (Finset (Fin 13)))
    (c5 : largeBlocks L → Fin 5)
    (low : pairBlocks L → Option (Fin 5))
    (hlow : LowMatchingCertificate L c5 low)
    (hdeg : ∀ v : Fin 13,
      ((residualPairEdges L low).filter fun e => v ∈ e).card ≤ 8)
    (hforest : ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v =>
        ((residualPairEdges L low).filter fun e => v ∈ e).card = 8) →
      B.Nonempty →
      ∃ x ∈ B, ((residualPairEdges L low).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    ∃ cp : pairBlocks L → Fin 13, PairEdgeListColoring L c5 cp :=
  pairListColoring_of_lowMatching_fourier L c5 low hlow hdeg hforest fournierEdgeColoring8

end HighPairFournierConcrete

#print axioms HighPairFournierConcrete.fournierEdgeColoring8
#print axioms HighPairFournierConcrete.pairListColoring_of_lowMatching
