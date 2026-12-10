import FiniteH4SupportSplitIntegration

/-!
# Sharpened support-split master integration

This version makes the colorable/high-pair lane explicit.  After the support-twelve and
highclique cases are removed, the remaining family is split directly according to whether the
large-block intersection graph is five-colorable.  Thus the constructive high-pair endpoint is
not asked to cover non-five-colorable instances already handled by lowclique enumeration.
-/

namespace FiniteH4SupportSplitSharpened

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open Order8LowcliqueH4Bridge
open Order6HighcliqueH4Interface
open LowcliqueColorableMasterSplit
open LowcliqueCriticalOrHighPairDichotomy
open E19Atomic E19AtomicMask
open Lowclique355IsomorphismCertificates
open Lowclique355GeneratorRowH4Interface
open FiniteH4MasterIntegration
open FiniteH4SupportSplitIntegration

/-- Constructive high-pair endpoint, restricted both to support thirteen and to the actual
five-colorable lane in which it is needed. -/
def HighPairColorableSupport13ColorableEndpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    ((largeBlocks L).biUnion id).card = 13 →
    6 ≤ (largeBlocks L).card →
    (largeBlocks L).card ≤ 11 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Sharpened support-split sufficiency theorem. -/
theorem color_of_exactH4Input_of_sharpenedSupportSplitEndpoints
    (hhighclique : HighcliqueExactSupport13Endpoint)
    (hforward : LowcliqueForwardCompletenessSupport13Endpoint)
    (hhighpair : HighPairColorableSupport13ColorableEndpoint)
    (hhindman : HindmanSupport12Endpoint)
    (L : Finset (Finset (Fin 13)))
    (h : ExactH4Input L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  by_cases hs12 : ((largeBlocks L).biUnion id).card = 12
  · exact hhindman L h hs12
  · have hs13 : ((largeBlocks L).biUnion id).card = 13 := by
      have hsalt := largeBlock_support_eq_12_or_13 L h.hsupport12
      rcases hsalt with hs | hs
      · exact False.elim (hs12 hs)
      · exact hs
    by_cases h6 : HasPairwiseSixCore L
    · obtain ⟨C,hsub,hcard,hpair⟩ := h6
      exact color_of_pairwiseSixCore_of_highcliqueSupport13Endpoint
        hhighclique L C hsub hcard hpair h.hsize h.hmax5 h.hlin h.hcov h.hcard55 hs13
    · obtain ⟨S,hSL,hlargeS,hdeg13,hcard20,hp2,hneg⟩ := h.hcore
      have hpeeled : IsH4PeeledCore L S := ⟨hSL,hlargeS,hdeg13,hcard20,hp2,hneg⟩
      by_cases hcol5 : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5
      · obtain ⟨c5,hc5⟩ := (colorable5_finsetBlockIntersectionGraph_iff_exists_coloring
          (largeBlocks L)).mp hcol5
        have hhigh := exists_pairDegree_ge_eight_of_fiveColorable_of_not_h4Packaged
          L S hneg c5 hc5
        exact hhighpair L S hpeeled h.hsize h.hmax5 h.hlin h.hcov h.hcard55 hs13 h.hm6 h.hm11 hcol5 hhigh
      · have hnot5 : ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 := hcol5
        obtain ⟨C,hsub,hcrit⟩ := exists_vertexCriticalBlockCore_of_largeNoncolorable L hnot5
        have hcost := largeBlock_cost_le_23_of_card55 L h.hsize h.hlin h.hcov h.hcard55
        have hcases := critical_core_card_cases_of_largeCost23_no7 L C hsub hcrit hcost
        rcases hcases with h6card | h8card | h9card | h10card | h11card
        · exfalso
          apply h6
          refine ⟨C,hsub,h6card,?_⟩
          exact pairwise_intersect_of_card6_isVertexCritical_finsetBlockGraph C h6card hcrit
        · exact False.elim (false_of_largeFamily_order8_existsCriticalCore_of_h4finite
            L h.hsize h.hlin h.hcov h.hcard55 h.hsupport12 ⟨C,hsub,hcrit,h8card⟩)
        · obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
            hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 h.hm6 h.hm11 hs13 h6 hnot5
          exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached
        · obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
            hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 h.hm6 h.hm11 hs13 h6 hnot5
          exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached
        · obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
            hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 h.hm6 h.hm11 hs13 h6 hnot5
          exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached

#print axioms color_of_exactH4Input_of_sharpenedSupportSplitEndpoints

end FiniteH4SupportSplitSharpened
