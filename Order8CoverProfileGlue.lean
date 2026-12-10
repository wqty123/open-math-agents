import Order8PointCliqueExtraction
import Order8ArithmeticGlue

/-!
Incidence-profile glue for order-8 exact clique covers.

This file connects the shape-count vector used by the aggregate certificate to the eight
vertex-incidence profile used by cost/support arithmetic.  The geometric cost/support facts
themselves are explicit hypotheses; the list/shape bookkeeping is closed here.
-/

namespace E19Order8CoverProfileGlue

open Finset
open E19Order8CoverCounting
open E19Order8ArithmeticGlue

/-- Number of cover cliques incident with core vertex `i`. -/
def incidenceAt (F : Finset (Finset (Fin 8))) (i : Fin 8) : ℕ :=
  (F.filter fun C => i ∈ C).card

/-- The eight vertex-incidence profile, in vertex order. -/
def incidenceList (F : Finset (Finset (Fin 8))) : List ℕ :=
  (List.finRange 8).map fun i => incidenceAt F i

/-- Shape-count vector in certificate order. -/
def shapeVector (F : Finset (Finset (Fin 8))) : List ℕ :=
  [countAA F, countAB F, countBB F, countAAB F, countABB F, countBBB F,
   countAABB F, countABBB F, countAABBB F]

theorem incidenceList_length (F : Finset (Finset (Fin 8))) :
    (incidenceList F).length = 8 := by
  simp [incidenceList]

theorem incidenceAt_eq_sum_indicator (F : Finset (Finset (Fin 8))) (i : Fin 8) :
    incidenceAt F i = ∑ C ∈ F, (if i ∈ C then 1 else 0) := by
  unfold incidenceAt
  rw [Finset.card_filter]

theorem clique_card_eq_vertex_indicator_sum (C : Finset (Fin 8)) :
    C.card = ∑ i : Fin 8, (if i ∈ C then 1 else 0) := by
  rw [← Finset.card_filter]
  congr 1
  ext i
  simp

theorem finRange_map_sum_eq_finset_sum (f : Fin 8 → ℕ) :
    ((List.finRange 8).map f).sum = ∑ i : Fin 8, f i := by
  rw [Finset.sum_fin_eq_sum_range]
  norm_num [Finset.sum_range_succ, List.finRange]
  simp
  omega

/-- Double counting of incidences over the eight vertices. -/
theorem incidenceList_sum_eq_sum_clique_cards (F : Finset (Finset (Fin 8))) :
    (incidenceList F).sum = ∑ C ∈ F, C.card := by
  calc
    (incidenceList F).sum = ∑ i : Fin 8, incidenceAt F i := by
      rw [incidenceList]
      exact finRange_map_sum_eq_finset_sum fun i => incidenceAt F i
    _ = ∑ i : Fin 8, ∑ C ∈ F, (if i ∈ C then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact incidenceAt_eq_sum_indicator F i
    _ = ∑ C ∈ F, ∑ i : Fin 8, (if i ∈ C then 1 else 0) := by
      exact Finset.sum_comm
    _ = ∑ C ∈ F, C.card := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [← clique_card_eq_vertex_indicator_sum C]


set_option maxRecDepth 100000 in
/-- Shape keys determine cardinality: `(A-count)+(B-count)` is the clique size. -/
theorem card_eq_shapeKey_add (C : Finset (Fin 8)) :
    C.card = (shapeKey C).1 + (shapeKey C).2 := by
  revert C
  decide

/-- The nine shape fibers partition the cover. -/
theorem sum_shapeFiber_card_eq_card
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (∑ key ∈ shapeKeys, (shapeFiber F key).card) = F.card := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := shapeKeys) (g := shapeKey)
    (fun C hC => shapeKey_mem_shapeKeys_of_clique C (hclique C hC) (hsize C hC))
    (fun _ => 1)
  calc
    (∑ key ∈ shapeKeys, (shapeFiber F key).card) =
        ∑ key ∈ shapeKeys, ∑ C ∈ shapeFiber F key, 1 := by
      apply Finset.sum_congr rfl
      intro key hk
      exact Finset.card_eq_sum_ones (shapeFiber F key)
    _ = ∑ C ∈ F, 1 := by
      simpa [shapeFiber] using hfib
    _ = F.card := (Finset.card_eq_sum_ones F).symm

/-- Finite expansion of total shape counts in certificate order. -/
theorem sum_shapeFiber_card_eq_shape_counts (F : Finset (Finset (Fin 8))) :
    (∑ key ∈ shapeKeys, (shapeFiber F key).card) =
      countAA F + countAB F + countBB F + countAAB F + countABB F + countBBB F +
        countAABB F + countABBB F + countAABBB F := by
  norm_num [shapeKeys, shapeFiber, countAA, countAB, countBB, countAAB, countABB,
    countBBB, countAABB, countABBB, countAABBB]
  omega

theorem aggregateQ_shapeVector_eq_card
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    E19Order8CoverCounting.Aggregate.aggregateQ (shapeVector F) = F.card := by
  rw [← sum_shapeFiber_card_eq_card F hclique hsize]
  rw [sum_shapeFiber_card_eq_shape_counts]
  rfl

/-- Fiber-weighted cardinality sum. -/
theorem sum_shapeFiber_size_weight_eq_sum_cards
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    (∑ key ∈ shapeKeys, (key.1 + key.2) * (shapeFiber F key).card) =
      ∑ C ∈ F, C.card := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := F) (t := shapeKeys) (g := shapeKey)
    (fun C hC => shapeKey_mem_shapeKeys_of_clique C (hclique C hC) (hsize C hC))
    (fun C => C.card)
  rw [← hfib]
  apply Finset.sum_congr rfl
  intro key hk
  symm
  unfold shapeFiber
  rw [Finset.sum_const_nat]
  · rw [Nat.mul_comm]
  · intro C hC
    have hkey : shapeKey C = key := (Finset.mem_filter.mp hC).2
    rw [← hkey]
    exact card_eq_shapeKey_add C

/-- Finite expansion of total incidence in certificate order. -/
theorem sum_shapeFiber_size_weight_eq_aggregateXA_add_XB (F : Finset (Finset (Fin 8))) :
    (∑ key ∈ shapeKeys, (key.1 + key.2) * (shapeFiber F key).card) =
      E19Order8CoverCounting.Aggregate.aggregateXA (shapeVector F) +
        E19Order8CoverCounting.Aggregate.aggregateXB (shapeVector F) := by
  norm_num [shapeKeys, shapeFiber, countAA, countAB, countBB, countAAB, countABB,
    countBBB, countAABB, countABBB, countAABBB, shapeVector,
    E19Order8CoverCounting.Aggregate.aggregateXA,
    E19Order8CoverCounting.Aggregate.aggregateXB]
  omega

theorem aggregateXA_add_XB_shapeVector_eq_incidence_sum
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5) :
    E19Order8CoverCounting.Aggregate.aggregateXA (shapeVector F) +
      E19Order8CoverCounting.Aggregate.aggregateXB (shapeVector F) =
        (incidenceList F).sum := by
  rw [incidenceList_sum_eq_sum_clique_cards]
  rw [← sum_shapeFiber_size_weight_eq_sum_cards F hclique hsize]
  exact (sum_shapeFiber_size_weight_eq_aggregateXA_add_XB F).symm


/-- Shape-vector arithmetic admissibility from the concrete eight-vertex incidence profile.
The remaining hypotheses are exactly the geometric inputs: incidence cap, incidence-minimal
cost bound, and support lower bound for the actual numbers of incidence-4/5 vertices. -/
theorem permitsArithmetic_shapeVector_of_profile
    (F : Finset (Finset (Fin 8)))
    (hclique : ∀ C ∈ F, IsOrder8Clique C)
    (hsize : ∀ C ∈ F, 2 ≤ C.card ∧ C.card ≤ 5)
    (hbnd : ∀ x ∈ incidenceList F, x ≤ 5)
    (hcost : incCost (incidenceList F) ≤ 23)
    (hsupport : 12 ≤ F.card + 24 - (incidenceList F).sum +
      countEq (incidenceList F) 4 + 2 * countEq (incidenceList F) 5) :
    E19Order8CoverCounting.Aggregate.permitsArithmetic (shapeVector F) = true := by
  have hpure := permitsCombinedArithmetic_of_profile F.card (incidenceList F)
    (incidenceList_length F) hbnd hcost hsupport
  have hq := aggregateQ_shapeVector_eq_card F hclique hsize
  have hx := aggregateXA_add_XB_shapeVector_eq_incidence_sum F hclique hsize
  unfold E19Order8CoverCounting.Aggregate.permitsArithmetic
  rw [hq, hx]
  exact hpure

#print axioms permitsArithmetic_shapeVector_of_profile
#print axioms incidenceList_sum_eq_sum_clique_cards
#print axioms aggregateQ_shapeVector_eq_card
#print axioms aggregateXA_add_XB_shapeVector_eq_incidence_sum


/-- Point-clique specialization: geometric linearity/adjacency supplies the clique and size
hypotheses, leaving only the three incidence-profile arithmetic inputs. -/
theorem pointCliqueCover_permitsArithmetic_of_profile
    {α : Type*} [Fintype α] [DecidableEq α] (B : Fin 8 → Finset α)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hbnd : ∀ x ∈ incidenceList (E19Order8CoverCounting.pointCliqueCover B), x ≤ 5)
    (hcost : incCost (incidenceList (E19Order8CoverCounting.pointCliqueCover B)) ≤ 23)
    (hsupport : 12 ≤
      (E19Order8CoverCounting.pointCliqueCover B).card + 24 -
        (incidenceList (E19Order8CoverCounting.pointCliqueCover B)).sum +
        countEq (incidenceList (E19Order8CoverCounting.pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (E19Order8CoverCounting.pointCliqueCover B)) 5) :
    E19Order8CoverCounting.Aggregate.permitsArithmetic
      [countAA (E19Order8CoverCounting.pointCliqueCover B),
       countAB (E19Order8CoverCounting.pointCliqueCover B),
       countBB (E19Order8CoverCounting.pointCliqueCover B),
       countAAB (E19Order8CoverCounting.pointCliqueCover B),
       countABB (E19Order8CoverCounting.pointCliqueCover B),
       countBBB (E19Order8CoverCounting.pointCliqueCover B),
       countAABB (E19Order8CoverCounting.pointCliqueCover B),
       countABBB (E19Order8CoverCounting.pointCliqueCover B),
       countAABBB (E19Order8CoverCounting.pointCliqueCover B)] = true := by
  let F := E19Order8CoverCounting.pointCliqueCover B
  change E19Order8CoverCounting.Aggregate.permitsArithmetic (shapeVector F) = true
  exact permitsArithmetic_shapeVector_of_profile F
    (E19Order8CoverCounting.pointCliqueCover_all_clique B adj_iff)
    (E19Order8CoverCounting.pointCliqueCover_sizes B adj_iff)
    hbnd hcost hsupport

#print axioms pointCliqueCover_permitsArithmetic_of_profile

end E19Order8CoverProfileGlue
