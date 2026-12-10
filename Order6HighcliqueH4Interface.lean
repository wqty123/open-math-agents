import Order8LowcliqueH4Bridge

/-!
# Order-six critical-core to highclique finite-leaf interface

This file isolates the semantic glue needed to instantiate the independently certified
highclique exact-support endpoint on a card-six vertex-critical large-block core in the
reduced dense `Fin 13` leaf.  The endpoint itself is passed as a hypothesis here so that this
integration layer remains independent of the large highclique enumeration import closure.
-/

namespace Order6HighcliqueH4Interface

open Order8LowcliqueH4Bridge
open Order8LowcliqueOMAAdapter
open scoped Classical

/-- Exact conclusion shape of the independently certified highclique finite artifact. -/
def HighcliqueExactSupportEndpoint : Prop :=
  ∀ (T : ℕ) (L C : Finset (Finset (Fin 13))), C.card = 6 →
    (C ⊆ L.filter fun b => 3 ≤ b.card) →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5) →
    ((∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1)) ≤ 23) →
    (((L.filter fun b => 3 ≤ b.card).biUnion id).card = T) →
    12 ≤ T →
    (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

lemma largeBlock_cost_eq_choose_sum
    (L : Finset (Finset (Fin 13))) :
    (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) =
      ∑ a ∈ largeBlocks L, (a.card.choose 2 - 1) := by
  exact Finset.sum_congr rfl fun a _ => div_cost_eq_choose_cost a

/-- Instantiate the highclique exact-support artifact on a card-six vertex-critical core in
the reduced dense `Fin 13` leaf.  All size, cost, support, linearity and pairwise-intersection
inputs are derived internally from the finite H4 geometry and criticality. -/
theorem color_of_exactH4_card6_vertexCriticalCore_of_highcliqueEndpoint
    (hendpoint : HighcliqueExactSupportEndpoint)
    (L C : Finset (Finset (Fin 13)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 6)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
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
    exact ⟨(Finset.mem_filter.mp ha).2,
      largeBlock_card_le_five_of_card6_core_cost23 L C hsub hcard hcostdiv ha⟩
  have hpair : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty :=
    pairwise_intersect_of_card6_isVertexCritical_finsetBlockGraph C hcard hcrit
  have hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    exact hlin a ((Finset.mem_filter.mp (hsub ha)).1)
      b ((Finset.mem_filter.mp (hsub hb)).1) hne
  let T := ((largeBlocks L).biUnion id).card
  have hT12 : 12 ≤ T := hsupport12
  have hsubfilter : C ⊆ L.filter fun b => 3 ≤ b.card := hsub
  have hsizefilter : ∀ a ∈ L.filter (fun b => 3 ≤ b.card), 3 ≤ a.card ∧ a.card ≤ 5 := hsize35
  have hcostfilter : (∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1)) ≤ 23 := hcostchoose
  have hsupportT : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = T := rfl
  exact hendpoint T L C hcard hsubfilter hsize hlin hsizefilter hcostfilter hsupportT hT12 hlinC hpair

#print axioms color_of_exactH4_card6_vertexCriticalCore_of_highcliqueEndpoint

end Order6HighcliqueH4Interface
