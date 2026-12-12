import Order8Core21CompletionGlue
import Order8GeometricProfile
import Order8PointCliqueExtraction
import Order8ExtraBlockCost
import Order8RawMinTreeReflection

/-!
# Geometric glue for the order-8 `m≥9` branch

Given the eight indexed critical-core blocks, strict embedding in a larger family lowers the
pair-cost budget to 21.  This file transfers that budget to the point-clique exact cover and
constructs the corresponding unshaped semantic completion.
-/

namespace E19Order8GeometricProfile

open E19Order8CoverCounting E19Order8ArithmeticGlue E19Order8CoverProfileGlue

/-- Cost cap transfer from the standard geometric pair-cost budget at the stricter `m≥9` cap 21. -/
theorem incCost_le21_of_pair_cost_budget
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 21) :
    incCost (incidenceList (pointCliqueCover B)) ≤ 21 := by
  apply le_trans (incCost_incidenceList_le_block_costs B linear (fun i => (hsize i).2))
  apply le_trans _ hcost
  apply Finset.sum_le_sum
  intro i hi
  rw [costOf_eq_pair_cost_of_size (hsize i).1 (hsize i).2]

#print axioms incCost_le21_of_pair_cost_budget

end E19Order8GeometricProfile

namespace Order8RawMinSemantic

open Order8BitDFS E19Order8CoverCounting E19Order8ArithmeticGlue E19Order8CoverProfileGlue E19Order8GeometricProfile ExactCoverTreeReflection

/-- Geometric exact-cover completion for the `m≥9` branch.  The hypotheses are exactly the
indexed critical-core geometry plus the strict pair-cost budget `≤21` derived from the extra
large block. -/
theorem core21_completion_of_geometry
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 21) :
    ∃ T, Completion core21Problem ⟨∅,0,0⟩ T := by
  refine ⟨rowIndexedFamily (pointCliqueCover B), ?_⟩
  apply rowIndexed_completion_core21
  · exact pointCliqueCover_exactCover B linear adj_iff
  · exact pointCliqueCover_all_clique B adj_iff
  · exact pointCliqueCover_sizes B adj_iff
  · intro v
    exact incidenceList_le_five_of_block_sizes B linear (fun i => (hsize i).2)
      (incidenceAt (pointCliqueCover B) v) (by
        rw [incidenceList, List.mem_map]
        exact ⟨v, List.mem_finRange v, rfl⟩)
  · exact incCost_le21_of_pair_cost_budget B linear hsize hpaircost

#print axioms core21_completion_of_geometry

/-- Embedded form of the `m≥9` geometric completion theorem.  The strict inequality `8<m`
explicitly yields an extra large block; its pair-cost is at least two, so the total budget 23
leaves budget 21 for the eight critical-core blocks. -/
theorem core21_completion_of_embedded_geometry
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed) (hm : 8 < m)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23) :
    ∃ T, Completion core21Problem ⟨∅,0,0⟩ T := by
  let coreB : Fin 8 → Finset α := fun i => A (embed i)
  let costs : Fin m → Nat := fun j => (A j).card * ((A j).card - 1) / 2 - 1
  have hpaircore : (∑ i : Fin 8, ((coreB i).card * ((coreB i).card - 1) / 2 - 1)) ≤ 21 := by
    change (∑ i : Fin 8, costs (embed i)) ≤ 21
    apply Order8ExtraBlockCost.core_cost_le21_of_embedded_extra_block costs embed hinj hm hbudget
    intro j hjextra
    exact Order8ExtraBlockCost.pair_cost_two_le_of_size_three_le (hsize j).1
  apply core21_completion_of_geometry coreB linear adj_iff
  · intro i
    exact hsize (embed i)
  · exact hpaircore

#print axioms core21_completion_of_embedded_geometry



/-- The direct indexed form of the `m≥9` obstruction: the cost-21 exact-cover scan rules
out every geometric core satisfying linearity and order-8 adjacency alignment. -/
theorem no_geometry_of_pair_cost_budget21
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 21) :
    False := by
  exact no_completion_rawmin_cost21
    (core21_completion_of_geometry B linear adj_iff hsize hpaircost)

/-- Final `m≥9` obstruction.  The strict inequality `8<m` gives an extra large block of cost
at least two; the global pair-cost budget 23 therefore leaves only 21 for the embedded core,
which is impossible by the reflected raw-minimum exact-cover scan. -/
theorem no_embedded_geometry_m9
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed) (hm : 8 < m)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23) :
    False := by
  exact no_completion_rawmin_cost21
    (core21_completion_of_embedded_geometry A embed hinj hm linear adj_iff hsize hbudget)

#print axioms no_geometry_of_pair_cost_budget21
#print axioms no_embedded_geometry_m9

end Order8RawMinSemantic
