import HighPairEdge9ColorReduction
import LowcliqueSupport13HighPairCases

/-!
# Arithmetic exclusion of four-colorable high-pair residual rows

If the large-block intersection graph is four-colorable and the ambient pair graph has maximum
degree at most eight, then the H4 packaged witness already exists.  Such a row cannot satisfy the
negative hypothesis inside `IsH4PeeledCore`, so it lies outside the residual finite-certificate lane.
-/

namespace HighPairColorable4ArithmeticExclusion

open Finset
open scoped Classical
open LowcliqueHighPairLocalCases
open LowcliqueCriticalOrHighPairDichotomy
open HighPairEdge9ColorReduction
open Order8LowcliqueOMAAdapter

theorem not_isH4PeeledCore_of_largeColorable4_pairDeg_le_eight
    (L S : Finset (Finset (Fin 13)))
    (hSL : S ⊆ L)
    (hlarge4 : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 4)
    (hdegfull : ∀ v : Fin 13, pairDeg L v ≤ 8) :
    ¬ IsH4PeeledCore L S := by
  classical
  obtain ⟨c4,hc4⟩ := (colorable4_finsetBlockIntersectionGraph_iff_exists_coloring
    (largeBlocks L)).mp hlarge4
  have hpack : LowcliqueColorableMasterSplit.H4PackagedColoringExists L S := by
    refine ⟨4, c4, hc4, ?_⟩
    intro v
    have hle : (S.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ pairDeg L v := by
      rw [pairDeg]
      apply Finset.card_le_card
      intro e he
      rw [Finset.mem_filter] at he ⊢
      exact ⟨hSL he.1, he.2⟩
    have hf := hdegfull v
    omega
  intro hcore
  rcases hcore with ⟨hsub, hlargein, hlocal, hcard, hpair, hneg⟩
  exact hneg hpack

#print axioms not_isH4PeeledCore_of_largeColorable4_pairDeg_le_eight

end HighPairColorable4ArithmeticExclusion
