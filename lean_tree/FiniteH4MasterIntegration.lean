import LowcliqueCriticalOrHighPairDichotomy
import Order6HighcliqueH4Interface
import Lowclique355GeneratorRowH4Interface

/-!
# Master integration contract for the finite dense H4 leaf

This file does not close the leaf by itself.  It isolates the exact three remaining endpoint
obligations and proves that they are sufficient:

1. the highclique exact-support terminal artifact;
2. raw forward-generator completeness for lowclique orders nine through eleven;
3. the constructive high-pair/five-colorable lane.

The order-six/order-eight critical cases and the critical-versus-high-pair dichotomy are
already formalized and are instantiated here without additional assumptions.
-/

namespace FiniteH4MasterIntegration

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

/-- Exact geometric/package hypotheses of the reduced finite dense H4 leaf. -/
structure ExactH4Input (L : Finset (Finset (Fin 13))) : Prop where
  hsize : ∀ a ∈ L, 2 ≤ a.card
  hmax5 : ∀ b ∈ L, b.card ≤ 5
  hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1
  hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e
  hcard55 : 55 ≤ L.card
  hm6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card
  hm11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11
  hsupport12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card
  hcore : ∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    (∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    20 ≤ S.card ∧
    (∃ e ∈ S, e.card = 2) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      ∀ v : Fin 13, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 13
  hpairdeg4 : ∃ v : Fin 13, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card
  hnosharp : ¬ ∃ K bmax : ℕ, 1 ≤ K ∧ 3 ≤ bmax ∧ (∀ a ∈ L, 3 ≤ a.card → a.card ≤ bmax) ∧
    ((L.filter fun a => 3 ≤ a.card).card ≤ K * (2 * K + 1) ∨
      ∀ v : Fin 13, (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ K) ∧
    (∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter fun a => 3 ≤ a.card).card + 2 * K ≤ 13 - b.card + 1) ∧
    (∀ b ∈ L, 3 ≤ b.card →
      (3 * bmax - 4) * ((L.filter fun a => 3 ≤ a.card).card - 1) < (bmax - 1) * (13 - b.card) ∨
      ∀ v : Fin 13, v ∉ b →
        2 * (L.filter fun a => 3 ≤ a.card).card +
          ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ 13 - b.card + 1)

/-- A pairwise-intersecting six-block highclique core inside the large blocks. -/
def HasPairwiseSixCore (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L ∧ C.card = 6 ∧
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty

/-- Remaining lowclique enumeration obligation.  It says exactly that the raw forward
generator (depths nine through eleven), whose rows have already been joined to independently kernel-checked round-robin
certificates, reaches every highclique-free non-five-colorable exact-H4 large-block family. -/
def LowcliqueForwardCompletenessEndpoint : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    9 ≤ (largeBlocks L).card →
    (largeBlocks L).card ≤ 11 →
    12 ≤ ((largeBlocks L).biUnion id).card →
    ¬ HasPairwiseSixCore L →
    ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    ∃ (wiso : Nat) (raw can : List Nat),
      (wiso, raw, can) ∈ lowclique355IsoRows ∧
      ∃ eraw : Fin 13 ≃ Fin 13,
        raw.toFinset.image (decode 13) =
          (largeBlocks L).image (Finset.map eraw.toEmbedding)

/-- Remaining constructive obligation in the five-colorable high-pair lane. -/
def HighPairColorableEndpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    12 ≤ ((largeBlocks L).biUnion id).card →
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- If a vertex-critical subfamily exists, the ambient large-block graph is not five-colorable:
otherwise restricting a five-coloring would five-color the critical core. -/
theorem not_colorable_of_vertexCritical_subfamily
    (L C : Finset (Finset (Fin 13)))
    (hsub : C ⊆ largeBlocks L)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5) :
    ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 := by
  intro hcol
  obtain ⟨col⟩ := hcol
  apply hcrit.1
  refine ⟨SimpleGraph.Coloring.mk (fun x : C => col ⟨x.1, hsub x.2⟩) ?_⟩
  intro x y hxy
  apply col.valid
  refine ⟨?_, hxy.2⟩
  intro heq
  apply hxy.1
  apply Subtype.ext
  exact congrArg (fun z : largeBlocks L => z.1) heq

/-- Direct highclique instantiation from a pairwise-intersecting six-core.  Unlike the
order-six critical-core interface, this does not need criticality: the highclique endpoint only
consumes the geometric pairwise-intersection property. -/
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
  exact hendpoint T L C hcard hsub hsize hlin hsize35 hcostchoose rfl hsupport12 hlinC hpair

/-- Master sufficiency theorem.  Apart from the three named endpoint propositions, all case
analysis and obstruction/color-transport reasoning needed for finite H4 is formalized here. -/
theorem color_of_exactH4Input_of_endpoints
    (hhighclique : HighcliqueExactSupportEndpoint)
    (hforward : LowcliqueForwardCompletenessEndpoint)
    (hhighpair : HighPairColorableEndpoint)
    (L : Finset (Finset (Fin 13)))
    (h : ExactH4Input L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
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
        have hm9' : 9 ≤ (largeBlocks L).card := by
          have hle := Finset.card_le_card hsub
          omega
        have hm11' : (largeBlocks L).card ≤ 11 := h.hm11
        have hsupport' : 12 ≤ ((largeBlocks L).biUnion id).card := h.hsupport12
        obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
          hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 hm9' hm11' hsupport' h6 hnot5
        exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached
      · have hnot5 := not_colorable_of_vertexCritical_subfamily L C hsub hcrit
        have hm9' : 9 ≤ (largeBlocks L).card := by
          have hle := Finset.card_le_card hsub
          omega
        have hm11' : (largeBlocks L).card ≤ 11 := h.hm11
        have hsupport' : 12 ≤ ((largeBlocks L).biUnion id).card := h.hsupport12
        obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
          hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 hm9' hm11' hsupport' h6 hnot5
        exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached
      · have hnot5 := not_colorable_of_vertexCritical_subfamily L C hsub hcrit
        have hm9' : 9 ≤ (largeBlocks L).card := by
          have hle := Finset.card_le_card hsub
          omega
        have hm11' : (largeBlocks L).card ≤ 11 := h.hm11
        have hsupport' : 12 ≤ ((largeBlocks L).biUnion id).card := h.hsupport12
        obtain ⟨wiso,raw,can,hmemiso,eraw,hreached⟩ :=
          hforward L h.hsize h.hmax5 h.hlin h.hcov h.hcard55 hm9' hm11' hsupport' h6 hnot5
        exact color_of_lowclique355_generator_row_reached L h.hsize h.hlin hmemiso eraw hreached
    · obtain ⟨S,hpeeled,hhigh⟩ := hhighlane
      exact hhighpair L S hpeeled h.hsize h.hmax5 h.hlin h.hcov h.hsupport12 hhigh

#print axioms color_of_exactH4Input_of_endpoints

end FiniteH4MasterIntegration
