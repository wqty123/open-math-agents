import Order8LowcliqueH4Bridge
import LowcliqueColorableMasterSplit

/-!
# Critical-core versus high-pair-degree dichotomy

This file connects the graph-coloring form of critical-core extraction with the exact packaged
coloring existential used in the reduced H4 leaf.
-/

namespace LowcliqueCriticalOrHighPairDichotomy

open Order8LowcliqueOMAAdapter
open LowcliqueColorableMasterSplit

/-- Function-style proper five-colorings of large blocks are exactly graph five-colorings of the
block-intersection graph. -/
theorem colorable5_finsetBlockIntersectionGraph_iff_exists_coloring
    {n : Nat} (C : Finset (Finset (Fin n))) :
    (finsetBlockIntersectionGraph C).Colorable 5 ↔
      ∃ c : C → Fin 5, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  constructor
  · intro hc
    obtain ⟨col⟩ := hc
    refine ⟨fun x => col x, ?_⟩
    intro A B hne hinter
    apply col.valid
    exact ⟨hne, hinter⟩
  · intro hc
    obtain ⟨c, hcproper⟩ := hc
    refine ⟨SimpleGraph.Coloring.mk c ?_⟩
    intro A B hab
    exact hcproper A B hab.1 hab.2

/-- Under the negative packaged-coloring hypothesis, every large-block family is in exactly one
of two lanes: either its large-block intersection graph contains a vertex-critical obstruction,
or some vertex has at least eight incident pair blocks in the peeled core `S`. -/
theorem exists_criticalBlockCore_or_highPairDegree
    (L S : Finset (Finset (Fin 13)))
    (hneg : ¬ H4PackagedColoringExists L S) :
    (∃ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L ∧
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5) ∨
    ∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  classical
  have hsplit := noFiveColoring_or_exists_pairDegree_ge_eight L S hneg
  rcases hsplit with hnofun | hhigh
  · left
    have hnot5 : ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 := by
      intro hc
      exact hnofun ((colorable5_finsetBlockIntersectionGraph_iff_exists_coloring
        (largeBlocks L)).mp hc)
    exact exists_vertexCriticalBlockCore_of_largeNoncolorable L hnot5
  · right
    exact hhigh

/-- Exact-H4 arithmetic strengthening of the master dichotomy.  In the critical lane, the
extracted core is already in one of the five possible orders `6/8/9/10/11`; order seven is
formally excluded. -/
theorem exists_criticalBlockCore_cardCases_or_highPairDegree
    (L S : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard55 : 55 ≤ L.card)
    (hneg : ¬ H4PackagedColoringExists L S) :
    (∃ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L ∧
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 ∧
      (C.card = 6 ∨ C.card = 8 ∨ C.card = 9 ∨ C.card = 10 ∨ C.card = 11)) ∨
    ∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  rcases exists_criticalBlockCore_or_highPairDegree L S hneg with hcritlane | hhigh
  · obtain ⟨C, hsub, hcrit⟩ := hcritlane
    left
    have hcost := Order8LowcliqueH4Bridge.largeBlock_cost_le_23_of_card55
      L hsize hlin hcov hcard55
    have hcases := Order8LowcliqueH4Bridge.critical_core_card_cases_of_largeCost23_no7
      L C hsub hcrit hcost
    exact ⟨C, hsub, hcrit, hcases⟩
  · exact Or.inr hhigh

/-- The peeled-core package exactly as it appears in the reduced H4 leaf. -/
def IsH4PeeledCore (L S : Finset (Finset (Fin 13))) : Prop :=
  S ⊆ L ∧
  (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
  (∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
  20 ≤ S.card ∧
  (∃ e ∈ S, e.card = 2) ∧
  ¬ H4PackagedColoringExists L S

/-- Exact-H4 master dichotomy.  Either the non-five-colorable lane yields a vertex-critical
large-block core of order `6/8/9/10/11`, or the five-colorable lane yields a peeled core and a
vertex of pair-degree at least eight in that same core. -/
theorem criticalCardCases_or_h4PeeledHighPair_of_exactH4
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hmax5 : ∀ b ∈ L, b.card ≤ 5)
    (hcard55 : 55 ≤ L.card)
    (_hm6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (_hm11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (_hsupport12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hcore : ∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      20 ≤ S.card ∧
      (∃ e ∈ S, e.card = 2) ∧
      ¬ H4PackagedColoringExists L S)
    (_hpairdeg : ∃ v : Fin 13, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card) :
    (∃ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L ∧
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 ∧
      (C.card = 6 ∨ C.card = 8 ∨ C.card = 9 ∨ C.card = 10 ∨ C.card = 11)) ∨
    (∃ S : Finset (Finset (Fin 13)), IsH4PeeledCore L S ∧
      ∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) := by
  obtain ⟨S, hSL, hlargeS, hdeg13, hcard20, hp2, hneg⟩ := hcore
  rcases exists_criticalBlockCore_cardCases_or_highPairDegree
    L S hsize hlin hcov hcard55 hneg with hcrit | hhigh
  · exact Or.inl hcrit
  · exact Or.inr ⟨S, ⟨hSL, hlargeS, hdeg13, hcard20, hp2, hneg⟩, hhigh⟩

#print axioms criticalCardCases_or_h4PeeledHighPair_of_exactH4

#print axioms exists_criticalBlockCore_cardCases_or_highPairDegree

#print axioms colorable5_finsetBlockIntersectionGraph_iff_exists_coloring
#print axioms exists_criticalBlockCore_or_highPairDegree

end LowcliqueCriticalOrHighPairDichotomy
