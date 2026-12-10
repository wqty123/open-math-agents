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
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The support of a large-block family in the thirteen-point universe is at most thirteen. -/
theorem largeSupport_card_le_13 (L : Finset (Finset (Fin 13))) :
    ((largeBlocks L).biUnion id).card ≤ 13 := by
  exact Finset.card_le_univ _

/-- Support-split master sufficiency theorem.  Compared with the three-endpoint master theorem,
this sharpens the remaining non-highclique obligations to support thirteen and isolates the
support-twelve Hindman constructive endpoint. -/
theorem color_of_exactH4Input_of_supportSplitEndpoints
    (hhighclique : HighcliqueExactSupportEndpoint)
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
      exact color_of_pairwiseSixCore_of_highcliqueEndpoint
        hhighclique L C hsub hcard hpair h.hsize h.hmax5 h.hlin h.hcov h.hcard55 h.hsupport12
    · have hdich := criticalCardCases_or_h4PeeledHighPair_of_exactH4
        L h.hsize h.hlin h.hcov h.hmax5 h.hcard55 h.hm6 h.hm11 h.hsupport12 h.hcore h.hpairdeg4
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
      · obtain ⟨S,hpeeled,hhigh⟩ := hhighlane
        exact hhighpair L S hpeeled h.hsize h.hmax5 h.hlin h.hcov hs13 hhigh

#print axioms color_of_exactH4Input_of_supportSplitEndpoints

end FiniteH4SupportSplitIntegration
