import Order8ScalarCriticalCoreInstantiation
import Order8ComplementCensusOutcome

/-!
# Critical-core obstruction from a complement-census outcome

This packages the exact final interface for a finite complement scan: the scan supplies a
three-way witness outcome for the core intersection graph, while the geometric side supplies
embedding, linearity, size, budget, support, no-six-clique, and non-five-colorability.
-/

namespace Order8ScalarCriticalCoreInstantiation

open E19Order8CoverCounting
open Order8CriticalCensus
open Order8ScalarLowcliqueCaseSplit

/-- If a finite census produces a complement outcome for the indexed-core intersection graph,
the order-eight geometric case is impossible. -/
theorem no_embedded_geometry_order8_of_criticalComplementOutcome
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (hfree : (coreIntersectionGraph A embed).CliqueFree 6)
    (hnot5 : ¬ (coreIntersectionGraph A embed).Colorable 5)
    (out : CriticalComplementOutcome (coreIntersectionGraph A embed))
    (hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have D := c5IsolatedDecomposition_of_criticalComplementOutcome
    (coreIntersectionGraph A embed) hfree hnot5 out
  exact no_embedded_geometry_order8_of_complement_decomposition
    A embed hinj linear D hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_criticalComplementOutcome

end Order8ScalarCriticalCoreInstantiation
