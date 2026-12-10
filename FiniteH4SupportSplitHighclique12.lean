import FiniteH4SupportSplitSharpened

/-!
# Support-split integration using the T-general highclique endpoint on support twelve

The sharpened architecture sends every support-twelve family to Hindman.  Since the certified
highclique theorem is T-general, pairwise-six-core support-twelve families can instead be closed
immediately by highclique.  This sharpens the Hindman obligation to the no-pairwise-six-core
remainder.
-/

namespace FiniteH4SupportSplitHighclique12

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open Order8LowcliqueH4Bridge
open Order6HighcliqueH4Interface
open LowcliqueColorableMasterSplit
open LowcliqueCriticalOrHighPairDichotomy
open Lowclique355IsomorphismCertificates
open Lowclique355GeneratorRowH4Interface
open FiniteH4MasterIntegration
open FiniteH4SupportSplitIntegration
open FiniteH4SupportSplitSharpened

/-- Hindman support-twelve endpoint after removing families with a pairwise-six large-block core. -/
def HindmanSupport12NoSixCoreEndpoint : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ExactH4Input L →
    ((largeBlocks L).biUnion id).card = 12 →
    ¬ HasPairwiseSixCore L →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- T-general pairwise-six-core reduction to the original highclique exact-support endpoint. -/
theorem color_of_pairwiseSixCore_of_highcliqueEndpoint
    (hendpoint : HighcliqueExactSupportEndpoint)
    (L C : Finset (Finset (Fin 13)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 6)
    (hpair : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hmax5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard55 : 55 ≤ L.card)
    (hsupport12 : 12 ≤ ((largeBlocks L).biUnion id).card) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  have hcostdiv := largeBlock_cost_le_23_of_card55 L hsize hlin hcov hcard55
  have hcostchoose : (∑ a ∈ largeBlocks L, (a.card.choose 2 - 1)) ≤ 23 := by
    rw [← largeBlock_cost_eq_choose_sum L]
    exact hcostdiv
  have hsize35 : ∀ a ∈ largeBlocks L, 3 ≤ a.card ∧ a.card ≤ 5 := by
    intro a ha
    exact ⟨(Finset.mem_filter.mp ha).2, hmax5 a (Finset.mem_filter.mp ha).1⟩
  have hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    exact hlin a ((Finset.mem_filter.mp (hsub ha)).1)
      b ((Finset.mem_filter.mp (hsub hb)).1) hne
  let T := ((largeBlocks L).biUnion id).card
  have hT12 : 12 ≤ T := hsupport12
  exact hendpoint T L C hcard hsub hsize hlin hsize35 hcostchoose rfl hT12 hlinC hpair

/-- Master sufficiency theorem with support-twelve highclique分流. -/
theorem color_of_exactH4Input_of_highclique12SupportSplitEndpoints
    (hhighgeneral : HighcliqueExactSupportEndpoint)
    (hhigh13 : HighcliqueExactSupport13Endpoint)
    (hforward : LowcliqueForwardCompletenessSupport13Endpoint)
    (hhighpair : FiniteH4SupportSplitSharpened.HighPairColorableSupport13ColorableEndpoint)
    (hhindman : HindmanSupport12NoSixCoreEndpoint)
    (L : Finset (Finset (Fin 13)))
    (h : ExactH4Input L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  by_cases hs12 : ((largeBlocks L).biUnion id).card = 12
  · by_cases h6 : HasPairwiseSixCore L
    · obtain ⟨C,hsub,hcard,hpair⟩ := h6
      exact color_of_pairwiseSixCore_of_highcliqueEndpoint
        hhighgeneral L C hsub hcard hpair h.hsize h.hmax5 h.hlin h.hcov h.hcard55 h.hsupport12
    · exact hhindman L h hs12 h6
  · have hs13 : ((largeBlocks L).biUnion id).card = 13 := by
      have hsalt := largeBlock_support_eq_12_or_13 L h.hsupport12
      rcases hsalt with hs | hs
      · exact False.elim (hs12 hs)
      · exact hs
    by_cases h6 : HasPairwiseSixCore L
    · obtain ⟨C,hsub,hcard,hpair⟩ := h6
      exact color_of_pairwiseSixCore_of_highcliqueSupport13Endpoint
        hhigh13 L C hsub hcard hpair h.hsize h.hmax5 h.hlin h.hcov h.hcard55 hs13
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

#print axioms color_of_exactH4Input_of_highclique12SupportSplitEndpoints

end FiniteH4SupportSplitHighclique12
