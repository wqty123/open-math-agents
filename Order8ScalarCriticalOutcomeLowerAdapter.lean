import Order8ScalarCriticalOutcomeInstantiation
import Order8ScalarLowerSizeAdapter

/-!
# Lower-size critical-outcome adapter

Natural large-block extraction gives only the lower size bound `3 ≤ |B|`.  This file derives
the upper bound from the actual pair-cost budget and exposes the finite-census outcome theorem
in that natural input form.
-/

namespace Order8ScalarCriticalCoreInstantiation

open E19Order8LargeBlockCost
open Order8ScalarLowerSizeAdapter Order8ScalarLowcliqueCaseSplit

/-- Finite-census outcome obstruction with the natural lower-only block-size input. -/
theorem no_embedded_geometry_order8_of_criticalComplementOutcome_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hnot5 : ¬ (coreIntersectionGraph A embed).Colorable 5)
    (out : Order8CriticalCensus.CriticalComplementOutcome (coreIntersectionGraph A embed))
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have hm8 : 8 ≤ m := by
    have hle : Fintype.card (Fin 8) ≤ Fintype.card (Fin m) :=
      Fintype.card_le_of_injective embed hinj
    simp at hle
    exact hle
  have hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5 := by
    intro j
    exact ⟨hlarge j,
      ambient_block_card_le_five_of_cost23 hm8 A hlarge hbudget j⟩
  exact no_embedded_geometry_order8_of_criticalComplementOutcome
    A embed hinj linear hfree hnot5 out hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_criticalComplementOutcome_lower

end Order8ScalarCriticalCoreInstantiation
