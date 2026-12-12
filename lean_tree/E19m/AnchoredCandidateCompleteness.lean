import E19m.HighcliqueLegality

/-!
Abstract completeness condition for anchored candidate tables.

The bitstream may prefilter candidates once per anchored core.  This file isolates the exact
mathematical reason that filter is complete: every block that is legally addable at any later
prefix containing that core was already size-3/4/5, core-linear, and individually cost-feasible
against the core.
-/

namespace E19AnchoredCandidateCompleteness

open E19HighcliqueLegality

/-- The exact one-time core-relative candidate predicate used by the anchored bitstream. -/
def CoreCandidate (core : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧
    (∀ U ∈ core, (B ∩ U).card ≤ 1) ∧
    familyCost core + E19SupportReachability.excessCost B ≤ 23

/-- If `B` is executable-legally addable to any prefix `W` that already contains the anchored
core, then `B` passes the one-time core-relative candidate filter.  Thus enumeration of all
bitmasks satisfying `CoreCandidate` loses no later legal extension. -/
theorem coreCandidate_of_legal_of_core_subset
    (core W : Finset (Finset (Fin 13))) (hcore : core ⊆ W)
    (B : Finset (Fin 13))
    (hsize3 : 3 ≤ B.card) (hsize5 : B.card ≤ 5)
    (hlin : ∀ U ∈ W, (B ∩ U).card ≤ 1)
    (hcost : familyCost (insert B W) ≤ 23) :
    CoreCandidate core B := by
  refine ⟨hsize3,hsize5,?_,?_⟩
  · intro U hU
    exact hlin U (hcore hU)
  · have hsubcost : familyCost core + E19SupportReachability.excessCost B ≤ familyCost (insert B W) := by
      by_cases hBW : B ∈ W
      · have hself := hlin B hBW
        have hbcard : (B ∩ B).card = B.card := by simp
        omega
      · have hsplit : familyCost (insert B W) = familyCost W + E19SupportReachability.excessCost B := by
          dsimp [familyCost]
          rw [Finset.sum_insert hBW, Nat.add_comm]
        have hle : familyCost core ≤ familyCost W := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hcore
          intro x hxW hxnot
          exact Nat.zero_le _
        omega
    exact le_trans hsubcost hcost

/-- The same completeness consequence for the full semantic highclique legality predicate. -/
theorem coreCandidate_of_legalHighclique_of_core_subset
    (T : ℕ) (core W : Finset (Finset (Fin 13))) (hcore : core ⊆ W)
    (B : Finset (Fin 13)) (h : LegalHighclique T W B) :
    CoreCandidate core B :=
  coreCandidate_of_legal_of_core_subset core W hcore B h.1 h.2.1 h.2.2.1 h.2.2.2.1

#print axioms coreCandidate_of_legalHighclique_of_core_subset

end E19AnchoredCandidateCompleteness
