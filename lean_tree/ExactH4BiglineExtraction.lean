import FiniteH4MasterIntegration
import Order8LowcliqueH4Bridge
import CompletableBigline

/-!
# Extraction of the dense big-line family from an exact finite-H4 input

Any exact finite dense H4 input determines a valid big-line family consisting of its
size-at-least-three blocks.  The `55 ≤ |L|` density condition is exactly the cost-23
cap, and the H4 support hypothesis is exactly the dense-target support condition.
-/

namespace ExactH4BiglineExtraction

open Finset
open scoped Classical
open FiniteH4MasterIntegration
open Order8LowcliqueOMAAdapter
open Order8LowcliqueH4Bridge
open BiglineFamilyBasic
open CompletableBigline

/-- The large-block subfamily of an exact finite-H4 input is a valid big-line family. -/
theorem validBigline_largeBlocks_of_exactH4Input
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    ValidBigline (largeBlocks L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have haL : a ∈ L := (Finset.mem_filter.mp ha).1
    have ha3 : 3 ≤ a.card := (Finset.mem_filter.mp ha).2
    exact ⟨ha3, h.hmax5 a haL⟩
  · intro a ha b hb hab
    exact h.hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
  · have hcost := largeBlock_cost_le_23_of_card55 L h.hsize h.hlin h.hcov h.hcard55
    -- `lineCost` is literally the cost expression used by the finite-H4 arithmetic bridge.
    unfold familyCost lineCost
    exact hcost

/-- It is already a dense target, since pair lines are implicit in the dense completion. -/
theorem denseTarget_largeBlocks_of_exactH4Input
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    DenseTarget (largeBlocks L) := by
  exact ⟨validBigline_largeBlocks_of_exactH4Input h, by
    unfold support largeBlocks
    exact h.hsupport12⟩

/-- In particular, its large-block family is completable, with itself as completion. -/
theorem completable_largeBlocks_of_exactH4Input
    {L : Finset (Finset (Fin 13))} (h : ExactH4Input L) :
    Completable (largeBlocks L) := by
  refine ⟨largeBlocks L, ?_, denseTarget_largeBlocks_of_exactH4Input h⟩
  intro x hx
  exact hx

#print axioms validBigline_largeBlocks_of_exactH4Input
#print axioms denseTarget_largeBlocks_of_exactH4Input
#print axioms completable_largeBlocks_of_exactH4Input

end ExactH4BiglineExtraction
