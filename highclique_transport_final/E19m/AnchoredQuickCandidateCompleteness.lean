import E19m.AnchoredLegalityMonotonicity
import E19m.HighcliqueCandidates

/-!
Quick-legality candidate completeness for anchored proofcert enumeration.

The executable scan only enumerates the finite initial candidate list relative to the anchored
core.  This theorem shows that restriction is complete: any fresh block passing the quick test
against a later state containing that core was already an initial candidate.
-/

namespace E19AnchoredQuickCandidateCompleteness

open Finset
open E19SupportReachability
open E19HighcliqueLegality
open E19AnchoredLegalityMonotonicity
open E19HighcliqueCandidates

theorem isCandidateBlock_of_quickLegalHighclique_of_core_subset
    (core W : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (hcore : core ⊆ W) (hBW : B ∉ W) (h : QuickLegalHighclique W B) :
    isCandidateBlock core B := by
  classical
  refine ⟨h.1,h.2.1,?_,?_⟩
  · intro U hU
    exact h.2.2.1 U (hcore hU)
  · unfold initialCostFeasible familyCost
    have hBcore : B ∉ core := fun hBc => hBW (hcore hBc)
    have hsuminsert : (∑ x ∈ insert B core, excessCost x) =
        excessCost B + ∑ x ∈ core, excessCost x := by
      rw [Finset.sum_insert hBcore]
    have hinsub : insert B core ⊆ insert B W := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_insert.mpr (Or.inl rfl)
      · exact Finset.mem_insert.mpr (Or.inr (hcore hx))
    have hleinsert : (∑ x ∈ insert B core, excessCost x) ≤
        ∑ x ∈ insert B W, excessCost x := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hinsub
      intro x hx1 hx2
      exact Nat.zero_le _
    have hcostW : (∑ x ∈ insert B W, excessCost x) ≤ 23 := h.2.2.2
    omega

theorem mem_candidateBlocks_of_quickLegalHighclique_of_core_subset
    (core W : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (hcore : core ⊆ W) (hBW : B ∉ W) (h : QuickLegalHighclique W B) :
    B ∈ candidateBlocks core := by
  rw [mem_candidateBlocks_iff]
  exact isCandidateBlock_of_quickLegalHighclique_of_core_subset core W B hcore hBW h

#print axioms mem_candidateBlocks_of_quickLegalHighclique_of_core_subset
#print axioms isCandidateBlock_of_quickLegalHighclique_of_core_subset

end E19AnchoredQuickCandidateCompleteness
