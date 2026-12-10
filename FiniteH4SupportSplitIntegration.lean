import FiniteH4MasterIntegration

/-!
# Support-split master integration for the finite dense H4 leaf

Exact H4 forces the large-block support to have at least twelve points in a thirteen-point
universe, so the support is either twelve or thirteen.  The support-twelve case is exactly the
Hindman one-point-extension lane.  Hence lowclique enumeration and the harder r1/r2 high-pair
constructive lane are needed only for support thirteen.
-/

namespace FiniteH4SupportSplitIntegration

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

/-- Highclique exact-support endpoint restricted to support thirteen.  Support-twelve instances
are discharged by the Hindman branch before any clique case analysis. -/
def HighcliqueExactSupport13Endpoint : Prop :=
  ∀ (T : ℕ) (L C : Finset (Finset (Fin 13))), C.card = 6 →
    (C ⊆ L.filter fun b => 3 ≤ b.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5) →
    ((∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1)) ≤ 23) →
    (((L.filter fun b => 3 ≤ b.card).biUnion id).card = T) →
    T = 13 →
    (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Support-thirteen version of the pairwise-six-core reduction to the highclique endpoint. -/
theorem color_of_pairwiseSixCore_of_highcliqueSupport13Endpoint
    (hendpoint : HighcliqueExactSupport13Endpoint)
    (L C : Finset (Finset (Fin 13)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 6)
    (hpair : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hmax5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard55 : 55 ≤ L.card)
    (hsupport13 : ((largeBlocks L).biUnion id).card = 13) :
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
  have hT13 : T = 13 := hsupport13
  exact hendpoint T L C hcard hsub hsize hlin hsize35 hcostchoose rfl hT13 hlinC hpair

/-- Constructive endpoint for the support-twelve lane.  The Hindman color-shifting theorem reduces
this obligation to initial split colorings of the residual twelve-point spaces. -/
def HindmanSupport12Endpoint : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ExactH4Input L →
    ((largeBlocks L).biUnion id).card = 12 →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Lowclique forward-generator completeness, restricted to support thirteen.  Support-twelve
families are expected to be closed by the Hindman lane instead. -/
def LowcliqueForwardCompletenessSupport13Endpoint : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    6 ≤ (largeBlocks L).card →
    (largeBlocks L).card ≤ 11 →
    ((largeBlocks L).biUnion id).card = 13 →
    ¬ HasPairwiseSixCore L →
    ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    ∃ (wiso : Nat) (raw can : List Nat),
      (wiso, raw, can) ∈ lowclique355IsoRows ∧
      ∃ eraw : Fin 13 ≃ Fin 13,
        raw.toFinset.image (decode 13) =
          (largeBlocks L).image (Finset.map eraw.toEmbedding)

/-- Constructive high-pair endpoint, restricted to support thirteen.  In support twelve the
high-pair vertex is always the r0 one-point vertex and is handled by the Hindman lane. -/
def HighPairColorableSupport13Endpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Strengthened exact-H4 dichotomy: the high-pair branch carries the fact that the large-block
intersection graph is five-colorable.  This avoids mixing the constructive high-pair endpoint with
non-five-colorable critical rows. -/
theorem criticalCardCases_or_h4PeeledHighPairColorable_of_exactH4
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard55 : 55 ≤ L.card)
    (hcore : ∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      20 ≤ S.card ∧
      (∃ e ∈ S, e.card = 2) ∧
      ¬ H4PackagedColoringExists L S) :
    (∃ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L ∧
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 ∧
      (C.card = 6 ∨ C.card = 8 ∨ C.card = 9 ∨ C.card = 10 ∨ C.card = 11)) ∨
    (∃ S : Finset (Finset (Fin 13)), IsH4PeeledCore L S ∧
      (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 ∧
      ∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) := by
  classical
  obtain ⟨S, hSL, hlargeS, hdeg13, hcard20, hp2, hneg⟩ := hcore
  by_cases h5fun : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · right
    have hcol : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 :=
      (colorable5_finsetBlockIntersectionGraph_iff_exists_coloring (largeBlocks L)).mpr h5fun
    obtain ⟨c3, hc3⟩ := h5fun
    have hhigh := exists_pairDegree_ge_eight_of_fiveColorable_of_not_h4Packaged
      L S hneg c3 hc3
    exact ⟨S, ⟨hSL, hlargeS, hdeg13, hcard20, hp2, hneg⟩, hcol, hhigh⟩
  · left
    have hnot5 : ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 := by
      intro hc
      exact h5fun ((colorable5_finsetBlockIntersectionGraph_iff_exists_coloring
        (largeBlocks L)).mp hc)
    obtain ⟨C, hsub, hcrit⟩ := exists_vertexCriticalBlockCore_of_largeNoncolorable L hnot5
    have hcost := largeBlock_cost_le_23_of_card55 L hsize hlin hcov hcard55
    have hcases := critical_core_card_cases_of_largeCost23_no7 L C hsub hcrit hcost
    exact ⟨C, hsub, hcrit, hcases⟩

/-- The support of a large-block family in the thirteen-point universe is at most thirteen. -/
theorem largeSupport_card_le_13 (L : Finset (Finset (Fin 13))) :
    ((largeBlocks L).biUnion id).card ≤ 13 := by
  exact Finset.card_le_univ _

/-- Support-split master sufficiency theorem.  Compared with the three-endpoint master theorem,
this sharpens the remaining non-highclique obligations to support thirteen and isolates the
support-twelve Hindman constructive endpoint. -/
theorem color_of_exactH4Input_of_supportSplitEndpoints
    (hhighclique : HighcliqueExactSupport13Endpoint)
    (hforward : LowcliqueForwardCompletenessSupport13Endpoint)
    (hhighpair : HighPairColorableSupport13Endpoint)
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
    · have hdich := criticalCardCases_or_h4PeeledHighPairColorable_of_exactH4
        L h.hsize h.hlin h.hcov h.hcard55 h.hcore
      rcases hdich with hcritlane | hhighlane
      · obtain ⟨C,hsub,hcrit,hcases⟩ := hcritlane
        rcases hcases with h6card | h8card | h9card | h10card | h11card
        · exfalso
          apply h6
          refine ⟨C,hsub,h6card,?_⟩
          exact pairwise_intersect_of_card6_isVertexCritical_finsetBlockGraph C h6card hcrit
        · exact False.elim (false_of_largeFamily_order8_existsCriticalCore_of_h4finite
            L h.hsize h.hlin h.hcov h.hcard55 h.hsupport12 ⟨C,hsub,hcrit,h8card⟩)
        · have hnot5 := not_colorable_of_vertexCritical_subfamily L C hsub hcrit
          obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
            hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 h.hm6 h.hm11 hs13 h6 hnot5
          exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached
        · have hnot5 := not_colorable_of_vertexCritical_subfamily L C hsub hcrit
          obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
            hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 h.hm6 h.hm11 hs13 h6 hnot5
          exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached
        · have hnot5 := not_colorable_of_vertexCritical_subfamily L C hsub hcrit
          obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
            hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 h.hm6 h.hm11 hs13 h6 hnot5
          exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached
      · obtain ⟨S,hpeeled,hcol,hhigh⟩ := hhighlane
        exact hhighpair L S hpeeled h.hsize h.hmax5 h.hlin h.hcov hs13 hcol hhigh

#print axioms color_of_exactH4Input_of_supportSplitEndpoints

end FiniteH4SupportSplitIntegration
