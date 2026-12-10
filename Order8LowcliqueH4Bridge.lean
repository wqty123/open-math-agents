import Order8LowcliqueOMAAdapter
import CriticalSmallOrder

/-!
# Finite H4-side cost/support transport for the order-eight lowclique adapter

This file contains only the small arithmetic bridge from the reduced `Fin 13` high-block-count
leaf to the cost/support inputs of `Order8LowcliqueOMAAdapter`.
-/

namespace Order8LowcliqueH4Bridge

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter

/-- Global pair-counting identity on any complete linear space `(Fin n, L)`. -/
lemma sum_choose_two_eq {n : ℕ} (L : Finset (Finset (Fin n)))
    (_hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, a.card.choose 2 = n.choose 2 := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hP_card : P.card = n.choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hpw : (L : Set (Finset (Fin n))).PairwiseDisjoint (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := Finset.mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := Finset.mem_powersetCard.mp hp2
    have hsub : p ⊆ a ∩ b := Finset.subset_inter hpa hpb
    have h2le : 2 ≤ (a ∩ b).card := hp2c ▸ Finset.card_le_card hsub
    have := hlin a ha b hb hab
    omega
  have hunion : L.biUnion (fun a => a.powersetCard 2) = P := by
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_powersetCard, P, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨_, _, _, hc⟩; exact hc
    · intro hc
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨e, heL, hie, hje⟩ := hcov i j hij
      refine ⟨e, heL, ?_, hc⟩
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
  have hcard_eq := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, hP_card] at hcard_eq
  simpa only [Finset.card_powersetCard] using hcard_eq

/-- Excess-plus-cardinality identity: `∑_{a ∈ L} (C(|a|,2) - 1) + |L| = C(n, 2)`. -/
lemma sum_excess_add_card {n : ℕ} (L : Finset (Finset (Fin n)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) :
    ∑ a ∈ L, (a.card.choose 2 - 1) + L.card = n.choose 2 := by
  have hsum := sum_choose_two_eq L hsize hlin hcov
  have hge1 : ∀ a ∈ L, 1 ≤ a.card.choose 2 := fun a ha => by
    have h2 : (2 : ℕ).choose 2 = 1 := rfl
    exact h2 ▸ Nat.choose_le_choose 2 (hsize a ha)
  have hadd := Finset.sum_add_distrib (s := L) (f := fun a => a.card.choose 2 - 1) (g := fun _ => 1)
  have hcongr : ∑ a ∈ L, (a.card.choose 2 - 1 + 1) = ∑ a ∈ L, a.card.choose 2 :=
    Finset.sum_congr rfl fun a ha => Nat.sub_add_cancel (hge1 a ha)
  rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
  omega

/-- The division-form block cost used by the positive scan is the binomial excess cost. -/
lemma div_cost_eq_choose_cost (a : Finset (Fin 13)) :
    a.card * (a.card - 1) / 2 - 1 = a.card.choose 2 - 1 := by
  rw [Nat.choose_two_right]

/-- Pair blocks contribute zero excess, so the global excess sum is already the large-block cost. -/
lemma largeBlock_cost_eq_global_excess
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card) :
    (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) =
      ∑ a ∈ L, (a.card.choose 2 - 1) := by
  rw [Finset.sum_congr rfl (fun a _ => div_cost_eq_choose_cost a)]
  refine Finset.sum_subset (by intro x hx; exact (Finset.mem_filter.mp hx).1) ?_
  intro x hxL hxlarge
  have hlt3 : x.card < 3 := by
    by_contra hnot
    exact hxlarge (Finset.mem_filter.mpr ⟨hxL, Nat.le_of_not_gt hnot⟩)
  have hx2 := hsize x hxL
  have hcard2 : x.card = 2 := by omega
  simp [hcard2]

/-- In the reduced `Fin 13` high-block-count leaf, `55 ≤ |L|` is exactly the large-block
cost cap `≤ 23`. -/
theorem largeBlock_cost_le_23_of_card55
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard : 55 ≤ L.card) :
    (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23 := by
  have hid := sum_excess_add_card L hsize hlin hcov
  have h78 : (13 : ℕ).choose 2 = 78 := by decide
  rw [h78] at hid
  rw [largeBlock_cost_eq_global_excess L hsize]
  omega

/-- Large-block support in `Fin 13` is at most 13. -/
theorem largeBlock_support_le_13 (L : Finset (Finset (Fin 13))) :
    ((largeBlocks L).biUnion id).card ≤ 13 := by
  simpa using Finset.card_le_univ ((largeBlocks L).biUnion id)

/-- The H4 support lower bound upgrades to the exact support alternative used by the scan. -/
theorem largeBlock_support_eq_12_or_13
    (L : Finset (Finset (Fin 13)))
    (hsupport : 12 ≤ ((largeBlocks L).biUnion id).card) :
    ((largeBlocks L).biUnion id).card = 12 ∨ ((largeBlocks L).biUnion id).card = 13 := by
  have hle := largeBlock_support_le_13 L
  omega


/-- Every large block has excess cost at least two. -/
lemma cost_ge_two_of_large {n : Nat} {a : Finset (Fin n)} (ha : 3 ≤ a.card) :
    2 ≤ a.card * (a.card - 1) / 2 - 1 := by
  have hchoose : 3 ≤ a.card.choose 2 := by
    have hbase : (3 : ℕ).choose 2 = 3 := by decide
    rw [← hbase]
    exact Nat.choose_le_choose 2 ha
  rw [← Nat.choose_two_right a.card]
  omega

/-- Cost `≤ 23` bounds any critical core contained in the large-block family by order eleven:
each core block is large and therefore contributes at least two to the cost budget. -/
theorem core_card_le_11_of_largeCost23
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23) :
    C.card ≤ 11 := by
  let cost : Finset (Fin n) → Nat := fun a => a.card * (a.card - 1) / 2 - 1
  have hsumCge : 2 * C.card ≤ ∑ a ∈ C, cost a := by
    have hs : (∑ a ∈ C, (2 : Nat)) = 2 * C.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (hsub hx)).2
  have hmono : ∑ a ∈ C, cost a ≤ ∑ a ∈ largeBlocks L, cost a := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => Nat.zero_le _)
  have htotal : ∑ a ∈ largeBlocks L, cost a ≤ 23 := by
    simpa [cost] using hcost
  omega

#print axioms core_card_le_11_of_largeCost23


/-- A five-vertex-critical block-intersection core has order at least six. -/
theorem six_le_card_of_isVertexCritical_finsetBlockGraph
    {n : Nat} (C : Finset (Finset (Fin n)))
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5) :
    6 ≤ C.card := by
  classical
  have hne : Nonempty C := by
    by_contra hnone
    have : IsEmpty C := not_nonempty_iff.mp hnone
    have hcol : (finsetBlockIntersectionGraph C).Colorable 5 := by
      refine ⟨SimpleGraph.Coloring.mk (fun _ => 0) ?_⟩
      intro a b hab
      exact IsEmpty.elim inferInstance a
    exact hcrit.1 hcol
  obtain ⟨v⟩ := hne
  have hdeg5 := E19CriticalSubgraph.degree_ge_of_isVertexCritical hcrit v
  have hdeglt := (finsetBlockIntersectionGraph C).degree_lt_card_verts v
  have hcardv : Fintype.card C = C.card := by simp
  omega

#print axioms six_le_card_of_isVertexCritical_finsetBlockGraph


/-- Under the cost-23 budget, every five-vertex-critical large-block core has one of the
possible orders `6,7,8,9,10,11`.  This is the arithmetic frame of the critical-core case split. -/
theorem critical_core_card_cases_of_largeCost23
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23) :
    C.card = 6 ∨ C.card = 7 ∨ C.card = 8 ∨ C.card = 9 ∨ C.card = 10 ∨ C.card = 11 := by
  have hlower := six_le_card_of_isVertexCritical_finsetBlockGraph C hcrit
  have hupper := core_card_le_11_of_largeCost23 L C hsub hcost
  omega

#print axioms critical_core_card_cases_of_largeCost23

/-- Order-eight obstruction from the existence of one order-eight critical block core.  This is
the correct case-split shape: upstream only needs the extracted core in the order-eight branch,
not the stronger and generally implausible claim that every critical core has order eight. -/
theorem false_of_largeFamily_order8_of_existsVertexCriticalBlockCore
    {n : Nat} (L : Finset (Finset (Fin n)))
    (hexists : ∃ C : Finset (Finset (Fin n)), C ⊆ largeBlocks L ∧
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 ∧ C.card = 8)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23)
    (hsupport : ((largeBlocks L).biUnion id).card = 12 ∨ ((largeBlocks L).biUnion id).card = 13) :
    False := by
  obtain ⟨C,hsub,hcrit,hcard⟩ := hexists
  exact false_of_largeFamily_order8_vertexCriticalBlockCore
    L C hsub hcard hcrit hlin hcost hsupport

#print axioms false_of_largeFamily_order8_of_existsVertexCriticalBlockCore

/-- Finite-H4 bridge in the natural order-eight case shape: one extracted critical core has
order eight. -/
theorem false_of_largeFamily_order8_existsCriticalCore_of_h4finite
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard55 : 55 ≤ L.card)
    (hsupport12 : 12 ≤ ((largeBlocks L).biUnion id).card)
    (hexists : ∃ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L ∧
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 ∧ C.card = 8) :
    False := by
  exact false_of_largeFamily_order8_of_existsVertexCriticalBlockCore
    L hexists hlin
    (largeBlock_cost_le_23_of_card55 L hsize hlin hcov hcard55)
    (largeBlock_support_eq_12_or_13 L hsupport12)

#print axioms false_of_largeFamily_order8_existsCriticalCore_of_h4finite

/-- Finite-H4 instantiation bridge for the strongest order-eight adapter endpoint.  The only
inputs not derived here are precisely the chromatic/critical-core case-analysis inputs. -/
theorem false_of_largeFamily_order8_noncolorable_of_criticalCard8_of_h4finite
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hcard55 : 55 ≤ L.card)
    (hsupport12 : 12 ≤ ((largeBlocks L).biUnion id).card)
    (hnot5 : ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5)
    (hcardcrit : ∀ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L →
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 → C.card = 8) :
    False := by
  exact false_of_largeFamily_order8_noncolorable_of_criticalCard8
    L hnot5 hcardcrit hlin
    (largeBlock_cost_le_23_of_card55 L hsize hlin hcov hcard55)
    (largeBlock_support_eq_12_or_13 L hsupport12)

/-- Conditional H4-lane instantiation theorem.  This uses the exact hypotheses of the reduced
high-block-count high-`m` full-support leaf, plus the two remaining case-analysis inputs:
non-5-colorability of the large-block intersection graph and the order-eight critical-core
restriction.  Under those inputs the geometry is contradictory, so the required coloring exists
by `False.elim`. -/
theorem color_of_largeFamily_order8_noncolorable_criticalCard8_of_exactH4
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hmax5 : ∀ b ∈ L, b.card ≤ 5)
    (hcard55 : 55 ≤ L.card)
    (_hm6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (_hm11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hsupport12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (_hcore : ∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      20 ≤ S.card ∧
      (∃ e ∈ S, e.card = 2) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        ∀ v : Fin 13, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 13)
    (_hpairdeg : ∃ v : Fin 13, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card)
    (_hnosharp : ¬ ∃ K bmax : ℕ, 1 ≤ K ∧ 3 ≤ bmax ∧ (∀ a ∈ L, 3 ≤ a.card → a.card ≤ bmax) ∧
      ((L.filter fun a => 3 ≤ a.card).card ≤ K * (2 * K + 1) ∨
        ∀ v : Fin 13, (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ K) ∧
      (∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter fun a => 3 ≤ a.card).card + 2 * K ≤ 13 - b.card + 1) ∧
      (∀ b ∈ L, 3 ≤ b.card →
        (3 * bmax - 4) * ((L.filter fun a => 3 ≤ a.card).card - 1) < (bmax - 1) * (13 - b.card) ∨
        ∀ v : Fin 13, v ∉ b →
          2 * (L.filter fun a => 3 ≤ a.card).card +
            ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ 13 - b.card + 1))
    (hnot5 : ¬ (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5)
    (hcardcrit : ∀ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L →
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 → C.card = 8) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  exact False.elim (false_of_largeFamily_order8_noncolorable_of_criticalCard8_of_h4finite
    L hsize hlin hcov hcard55 hsupport12 hnot5 hcardcrit)

/-- Preferred exact-H4 order-eight lane: upstream supplies one extracted order-eight critical
core.  Unlike the `hcardcrit` version, this matches the actual order-case split semantics. -/
theorem color_of_largeFamily_order8_existsCriticalCore_of_exactH4
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (_hmax5 : ∀ b ∈ L, b.card ≤ 5)
    (hcard55 : 55 ≤ L.card)
    (_hm6 : 6 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (_hm11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hsupport12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (_hcore : ∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      20 ≤ S.card ∧
      (∃ e ∈ S, e.card = 2) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        ∀ v : Fin 13, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 13)
    (_hpairdeg : ∃ v : Fin 13, 4 ≤ (L.filter fun a => a.card = 2 ∧ v ∈ a).card)
    (_hnosharp : ¬ ∃ K bmax : ℕ, 1 ≤ K ∧ 3 ≤ bmax ∧ (∀ a ∈ L, 3 ≤ a.card → a.card ≤ bmax) ∧
      ((L.filter fun a => 3 ≤ a.card).card ≤ K * (2 * K + 1) ∨
        ∀ v : Fin 13, (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ K) ∧
      (∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter fun a => 3 ≤ a.card).card + 2 * K ≤ 13 - b.card + 1) ∧
      (∀ b ∈ L, 3 ≤ b.card →
        (3 * bmax - 4) * ((L.filter fun a => 3 ≤ a.card).card - 1) < (bmax - 1) * (13 - b.card) ∨
        ∀ v : Fin 13, v ∉ b →
          2 * (L.filter fun a => 3 ≤ a.card).card +
            ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ 13 - b.card + 1))
    (hexists : ∃ C : Finset (Finset (Fin 13)), C ⊆ largeBlocks L ∧
      E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5 ∧ C.card = 8) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  exact False.elim (false_of_largeFamily_order8_existsCriticalCore_of_h4finite
    L hsize hlin hcov hcard55 hsupport12 hexists)

#print axioms color_of_largeFamily_order8_existsCriticalCore_of_exactH4

#print axioms color_of_largeFamily_order8_noncolorable_criticalCard8_of_exactH4

#print axioms largeBlock_cost_le_23_of_card55
#print axioms largeBlock_support_eq_12_or_13
#print axioms false_of_largeFamily_order8_noncolorable_of_criticalCard8_of_h4finite


/-- An order-six five-critical block-intersection core is a pairwise-intersecting six-clique of
large blocks.  This is the exact finset-level input shape of the highclique terminal artifact. -/
theorem pairwise_intersect_of_card6_isVertexCritical_finsetBlockGraph
    {n : Nat} (C : Finset (Finset (Fin n))) (hcard : C.card = 6)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5) :
    ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty := by
  classical
  have hcardv : Fintype.card C = 6 := by simp [hcard]
  have htop := E19CriticalSmallOrder.eq_top_of_isVertexCritical_five_card6
    (finsetBlockIntersectionGraph C) hcardv hcrit
  intro a ha b hb hab
  let x : C := ⟨a,ha⟩
  let y : C := ⟨b,hb⟩
  have hxyv : x ≠ y := by
    intro hxy
    exact hab (congrArg Subtype.val hxy)
  have hadj : (finsetBlockIntersectionGraph C).Adj x y := by
    rw [htop]
    exact hxyv
  exact hadj.2

#print axioms pairwise_intersect_of_card6_isVertexCritical_finsetBlockGraph


noncomputable def coreFinsetEquivFin7 {n : Nat} (C : Finset (Finset (Fin n))) (hcard : C.card = 7) :
    C ≃ Fin 7 :=
  C.equivFin.trans (finCongr hcard)

/-- The natural block-intersection graph of a card-seven core relabelled on `Fin 7`. -/
noncomputable def relabelledFinsetBlockGraph7 {n : Nat} (C : Finset (Finset (Fin n)))
    (hcard : C.card = 7) : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧
    (((coreFinsetEquivFin7 C hcard).symm i).1 ∩ ((coreFinsetEquivFin7 C hcard).symm j).1).Nonempty
  symm := ⟨fun i j hij => by
    refine ⟨hij.1.symm,?_⟩
    simpa [Finset.inter_comm] using hij.2⟩
  loopless := ⟨fun i h => h.1 rfl⟩

noncomputable def relabelledFinsetBlockIso7 {n : Nat} (C : Finset (Finset (Fin n)))
    (hcard : C.card = 7) :
    relabelledFinsetBlockGraph7 C hcard ≃g finsetBlockIntersectionGraph C where
  toEquiv := (coreFinsetEquivFin7 C hcard).symm
  map_rel_iff' := by
    intro i j
    simp [relabelledFinsetBlockGraph7, finsetBlockIntersectionGraph]

/-- Finset-core form of the order-seven exclusion. -/
theorem not_isVertexCritical_finsetBlockGraph_card7
    {n : Nat} (C : Finset (Finset (Fin n))) (hcard : C.card = 7)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5) : False := by
  have hcritRelabel : E19CriticalSubgraph.IsVertexCritical
      (relabelledFinsetBlockGraph7 C hcard) 5 := by
    exact E19CriticalTransport.isVertexCritical_of_iso_forward
      (relabelledFinsetBlockIso7 C hcard) hcrit
  exact E19CriticalSmallOrder.not_isVertexCritical_five_fin7
    (relabelledFinsetBlockGraph7 C hcard) hcritRelabel

#print axioms not_isVertexCritical_finsetBlockGraph_card7

/-- Refined critical-core order split after the formal order-seven exclusion. -/
theorem critical_core_card_cases_of_largeCost23_no7
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L)
    (hcrit : E19CriticalSubgraph.IsVertexCritical (finsetBlockIntersectionGraph C) 5)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23) :
    C.card = 6 ∨ C.card = 8 ∨ C.card = 9 ∨ C.card = 10 ∨ C.card = 11 := by
  have hcases := critical_core_card_cases_of_largeCost23 L C hsub hcrit hcost
  rcases hcases with h6 | h7 | h8 | h9 | h10 | h11
  · exact Or.inl h6
  · exact False.elim (not_isVertexCritical_finsetBlockGraph_card7 C h7 hcrit)
  · exact Or.inr (Or.inl h8)
  · exact Or.inr (Or.inr (Or.inl h9))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h10)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h11)))

#print axioms critical_core_card_cases_of_largeCost23_no7


lemma cost_ge_14_of_card6 {n : Nat} {a : Finset (Fin n)} (ha : 6 ≤ a.card) :
    14 ≤ a.card * (a.card - 1) / 2 - 1 := by
  have hchoose : 15 ≤ a.card.choose 2 := by
    have hbase : (6 : ℕ).choose 2 = 15 := by decide
    rw [← hbase]
    exact Nat.choose_le_choose 2 ha
  rw [← Nat.choose_two_right a.card]
  omega

/-- A card-six large critical core consumes so much of the cost-23 budget that no large block
inside or outside the core can have size six or more.  Thus all large blocks have size at most
five, the size window required by the highclique exact-support artifact. -/
theorem largeBlock_card_le_five_of_card6_core_cost23
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 6)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23)
    {a : Finset (Fin n)} (ha : a ∈ largeBlocks L) :
    a.card ≤ 5 := by
  classical
  by_contra hgt
  have hge6 : 6 ≤ a.card := by omega
  let cost : Finset (Fin n) → Nat := fun x => x.card * (x.card - 1) / 2 - 1
  have hca : 14 ≤ cost a := cost_ge_14_of_card6 hge6
  have hsuberase : C.erase a ⊆ (largeBlocks L).erase a := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, hsub hx.2⟩
  have hsumCge : 2 * (C.erase a).card ≤ ∑ x ∈ C.erase a, cost x := by
    have hs : (∑ x ∈ C.erase a, (2 : Nat)) = 2 * (C.erase a).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (hsub (Finset.mem_erase.mp hx).2)).2
  have hcarderase : 5 ≤ (C.erase a).card := by
    rw [Finset.card_erase_eq_ite, hcard]
    split_ifs <;> omega
  have hsumsub : (∑ x ∈ C.erase a, cost x) ≤ ∑ x ∈ (largeBlocks L).erase a, cost x := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsuberase (fun x _ _ => Nat.zero_le _)
  have hersum : 10 ≤ ∑ x ∈ (largeBlocks L).erase a, cost x := by omega
  have hsplit := Finset.add_sum_erase (largeBlocks L) cost ha
  have htot : 24 ≤ ∑ x ∈ largeBlocks L, cost x := by omega
  have hcost' : (∑ x ∈ largeBlocks L, cost x) ≤ 23 := by
    simpa [cost] using hcost
  omega

#print axioms largeBlock_card_le_five_of_card6_core_cost23


lemma cost_ge_five_of_card4 {n : Nat} {a : Finset (Fin n)} (ha : 4 ≤ a.card) :
    5 ≤ a.card * (a.card - 1) / 2 - 1 := by
  have hchoose : 6 ≤ a.card.choose 2 := by
    have hbase : (4 : ℕ).choose 2 = 6 := by decide
    rw [← hbase]
    exact Nat.choose_le_choose 2 ha
  rw [← Nat.choose_two_right a.card]
  omega

/-- In a card-eleven core under the cost-23 budget, every core block is a triple:
one size-four-or-larger member would already force cost at least `5+10*2=25`. -/
theorem largeBlock_card_eq_three_of_card11_core_cost23
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 11)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23)
    {a : Finset (Fin n)} (haC : a ∈ C) :
    a.card = 3 := by
  classical
  have haLarge := hsub haC
  have hge3 := (Finset.mem_filter.mp haLarge).2
  by_contra hne3
  have hge4 : 4 ≤ a.card := by omega
  let cost : Finset (Fin n) → Nat := fun x => x.card * (x.card - 1) / 2 - 1
  have hca : 5 ≤ cost a := cost_ge_five_of_card4 hge4
  have hsuberase : C.erase a ⊆ (largeBlocks L).erase a := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, hsub hx.2⟩
  have hsumCge : 2 * (C.erase a).card ≤ ∑ x ∈ C.erase a, cost x := by
    have hs : (∑ x ∈ C.erase a, (2 : Nat)) = 2 * (C.erase a).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (hsub (Finset.mem_erase.mp hx).2)).2
  have hcarderase : (C.erase a).card = 10 := by
    rw [Finset.card_erase_of_mem haC, hcard]
  have hsumsub : (∑ x ∈ C.erase a, cost x) ≤ ∑ x ∈ (largeBlocks L).erase a, cost x := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsuberase (fun x _ _ => Nat.zero_le _)
  have hersum : 20 ≤ ∑ x ∈ (largeBlocks L).erase a, cost x := by omega
  have haInLarge : a ∈ largeBlocks L := hsub haC
  have hsplit := Finset.add_sum_erase (largeBlocks L) cost haInLarge
  have htot : 25 ≤ ∑ x ∈ largeBlocks L, cost x := by omega
  have hcost' : (∑ x ∈ largeBlocks L, cost x) ≤ 23 := by
    simpa [cost] using hcost
  omega

/-- In a card-eleven core under the cost-23 budget there are no additional large blocks:
the eleven core triples already consume at least cost 22, while any additional large block
costs at least 2. -/
theorem largeBlocks_eq_of_card11_core_cost23
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 11)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23) :
    largeBlocks L = C := by
  classical
  apply Eq.symm
  apply Finset.Subset.antisymm hsub
  intro a haLarge
  by_contra haNotC
  let cost : Finset (Fin n) → Nat := fun x => x.card * (x.card - 1) / 2 - 1
  have hca : 2 ≤ cost a := cost_ge_two_of_large (Finset.mem_filter.mp haLarge).2
  have hsuberase : C ⊆ (largeBlocks L).erase a := by
    intro x hx
    rw [Finset.mem_erase]
    exact ⟨fun h => haNotC (h ▸ hx), hsub hx⟩
  have hsumCge : 2 * C.card ≤ ∑ x ∈ C, cost x := by
    have hs : (∑ x ∈ C, (2 : Nat)) = 2 * C.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (hsub hx)).2
  have hsumsub : (∑ x ∈ C, cost x) ≤ ∑ x ∈ (largeBlocks L).erase a, cost x := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsuberase (fun x _ _ => Nat.zero_le _)
  have hersum : 22 ≤ ∑ x ∈ (largeBlocks L).erase a, cost x := by omega
  have hsplit := Finset.add_sum_erase (largeBlocks L) cost haLarge
  have htot : 24 ≤ ∑ x ∈ largeBlocks L, cost x := by omega
  have hcost' : (∑ x ∈ largeBlocks L, cost x) ≤ 23 := by
    simpa [cost] using hcost
  omega

#print axioms largeBlock_card_eq_three_of_card11_core_cost23
#print axioms largeBlocks_eq_of_card11_core_cost23


lemma cost_ge_nine_of_card5 {n : Nat} {a : Finset (Fin n)} (ha : 5 ≤ a.card) :
    9 ≤ a.card * (a.card - 1) / 2 - 1 := by
  have hchoose : 10 ≤ a.card.choose 2 := by
    have hbase : (5 : ℕ).choose 2 = 10 := by decide
    rw [← hbase]
    exact Nat.choose_le_choose 2 ha
  rw [← Nat.choose_two_right a.card]
  omega

/-- Once a critical core has order at least nine, the cost-23 budget excludes size-five-or-larger
large blocks everywhere: such a block costs at least 9, while eight other core blocks cost at
least `8*2=16`, already exceeding the budget. -/
theorem largeBlock_card_le_four_of_card9_core_cost23
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : 9 ≤ C.card)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23)
    {a : Finset (Fin n)} (ha : a ∈ largeBlocks L) :
    a.card ≤ 4 := by
  classical
  by_contra hgt
  have hge5 : 5 ≤ a.card := by omega
  let cost : Finset (Fin n) → Nat := fun x => x.card * (x.card - 1) / 2 - 1
  have hca : 9 ≤ cost a := cost_ge_nine_of_card5 hge5
  have hsuberase : C.erase a ⊆ (largeBlocks L).erase a := by
    intro x hx
    rw [Finset.mem_erase] at hx ⊢
    exact ⟨hx.1, hsub hx.2⟩
  have hsumCge : 2 * (C.erase a).card ≤ ∑ x ∈ C.erase a, cost x := by
    have hs : (∑ x ∈ C.erase a, (2 : Nat)) = 2 * (C.erase a).card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (hsub (Finset.mem_erase.mp hx).2)).2
  have hcarderase : 8 ≤ (C.erase a).card := by
    have hpred := Finset.pred_card_le_card_erase (s:=C) (a:=a)
    omega
  have hsumsub : (∑ x ∈ C.erase a, cost x) ≤ ∑ x ∈ (largeBlocks L).erase a, cost x := by
    exact Finset.sum_le_sum_of_subset_of_nonneg hsuberase (fun x _ _ => Nat.zero_le _)
  have hersum : 16 ≤ ∑ x ∈ (largeBlocks L).erase a, cost x := by omega
  have hsplit := Finset.add_sum_erase (largeBlocks L) cost ha
  have htot : 25 ≤ ∑ x ∈ largeBlocks L, cost x := by omega
  have hcost' : (∑ x ∈ largeBlocks L, cost x) ≤ 23 := by
    simpa [cost] using hcost
  omega

#print axioms largeBlock_card_le_four_of_card9_core_cost23

/-- A card-ten core leaves cost slack at most three, so at most one additional large block
(a necessarily minimum-cost block) can occur outside the core. -/
theorem largeBlocks_card_le11_of_card10_core_cost23
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 10)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23) :
    (largeBlocks L).card ≤ 11 := by
  classical
  let cost : Finset (Fin n) → Nat := fun x => x.card * (x.card - 1) / 2 - 1
  let E := largeBlocks L \ C
  have hsumCge : 2 * C.card ≤ ∑ x ∈ C, cost x := by
    have hs : (∑ x ∈ C, (2 : Nat)) = 2 * C.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (hsub hx)).2
  have hsumEge : 2 * E.card ≤ ∑ x ∈ E, cost x := by
    have hs : (∑ x ∈ E, (2 : Nat)) = 2 * E.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have hdisj : Disjoint C E := by
    rw [Finset.disjoint_left]
    intro x hxC hxE
    exact (Finset.mem_sdiff.mp hxE).2 hxC
  have hsplit : (∑ x ∈ largeBlocks L, cost x) = (∑ x ∈ C, cost x) + ∑ x ∈ E, cost x := by
    have hu : largeBlocks L = C ∪ E := by
      rw [Finset.union_sdiff_of_subset hsub]
    rw [hu, Finset.sum_union hdisj]
  by_contra hgt
  have hcardlarge : 12 ≤ (largeBlocks L).card := by omega
  have hcardadd : (largeBlocks L).card = C.card + E.card := by
    have hu : largeBlocks L = C ∪ E := by
      rw [Finset.union_sdiff_of_subset hsub]
    calc (largeBlocks L).card = (C ∪ E).card := by rw [hu]
      _ = C.card + E.card := Finset.card_union_of_disjoint hdisj
  have hE2 : 2 ≤ E.card := by omega
  have hcost' : (∑ x ∈ largeBlocks L, cost x) ≤ 23 := by
    simpa [cost] using hcost
  omega

#print axioms largeBlocks_card_le11_of_card10_core_cost23

/-- A card-nine core leaves cost slack at most five, so at most two additional minimum-cost
large blocks can occur outside the core. -/
theorem largeBlocks_card_le11_of_card9_core_cost23
    {n : Nat} (L C : Finset (Finset (Fin n)))
    (hsub : C ⊆ largeBlocks L) (hcard : C.card = 9)
    (hcost : (∑ a ∈ largeBlocks L, (a.card * (a.card - 1) / 2 - 1)) ≤ 23) :
    (largeBlocks L).card ≤ 11 := by
  classical
  let cost : Finset (Fin n) → Nat := fun x => x.card * (x.card - 1) / 2 - 1
  let E := largeBlocks L \ C
  have hsumCge : 2 * C.card ≤ ∑ x ∈ C, cost x := by
    have hs : (∑ x ∈ C, (2 : Nat)) = 2 * C.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (hsub hx)).2
  have hsumEge : 2 * E.card ≤ ∑ x ∈ E, cost x := by
    have hs : (∑ x ∈ E, (2 : Nat)) = 2 * E.card := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [← hs]
    exact Finset.sum_le_sum fun x hx =>
      cost_ge_two_of_large (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have hdisj : Disjoint C E := by
    rw [Finset.disjoint_left]
    intro x hxC hxE
    exact (Finset.mem_sdiff.mp hxE).2 hxC
  have hsplit : (∑ x ∈ largeBlocks L, cost x) = (∑ x ∈ C, cost x) + ∑ x ∈ E, cost x := by
    have hu : largeBlocks L = C ∪ E := by
      rw [Finset.union_sdiff_of_subset hsub]
    rw [hu, Finset.sum_union hdisj]
  by_contra hgt
  have hcardlarge : 12 ≤ (largeBlocks L).card := by omega
  have hcardadd : (largeBlocks L).card = C.card + E.card := by
    have hu : largeBlocks L = C ∪ E := by
      rw [Finset.union_sdiff_of_subset hsub]
    calc (largeBlocks L).card = (C ∪ E).card := by rw [hu]
      _ = C.card + E.card := Finset.card_union_of_disjoint hdisj
  have hE3 : 3 ≤ E.card := by omega
  have hcost' : (∑ x ∈ largeBlocks L, cost x) ≤ 23 := by
    simpa [cost] using hcost
  omega

#print axioms largeBlocks_card_le11_of_card9_core_cost23

end Order8LowcliqueH4Bridge
