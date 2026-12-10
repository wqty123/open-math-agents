import HighPairFournierReduction
import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1

/-!
Concrete instantiation of the abstract Fournier interface by the already formalized
Erdos19 Fournier edge-coloring proof.
-/

namespace HighPairFournierConcrete

open HighPairFournierReduction
open Order8LowcliqueOMAAdapter
open HighPairEdgeColorReduction
open HighPairListEdgeColorReduction

theorem concreteFourierEdgeColoring : FournierEdgeColoringTheorem := by
  intro E h2 hdeg hforest
  exact E19Fournier.fournier_edge_coloring E 8 h2 hdeg hforest

theorem pairListColoring_of_lowMatching_concreteFourier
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
  pairListColoring_of_lowMatching_fourier L c5 low hlow hdeg hforest concreteFourierEdgeColoring

#print axioms concreteFourierEdgeColoring
#print axioms pairListColoring_of_lowMatching_concreteFourier

end HighPairFournierConcrete
