import E19m.HighcliqueLegality

/-!
Canonical finite candidate space for anchored highclique enumeration.

A candidate is any size-3/4/5 vertex set whose internal pairs do not repeat a pair already
inside the core and whose own excess cost fits the initial core budget.  Because the ambient
cover is linear, these are exactly the large blocks that can ever extend the core.
-/

namespace E19HighcliqueCandidates

open Finset
open E19SupportReachability
open E19HighcliqueLegality

def allBlocks13 : Finset (Finset (Fin 13)) :=
  (Finset.univ : Finset (Fin 13)).powerset

theorem mem_allBlocks13 (B : Finset (Fin 13)) : B ∈ allBlocks13 := by
  simp [allBlocks13]

def pairwiseCompatible (core : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  ∀ U ∈ core, (B ∩ U).card ≤ 1

def initialCostFeasible (core : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  familyCost core + excessCost B ≤ 23

def isCandidateBlock (core : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Prop :=
  3 ≤ B.card ∧ B.card ≤ 5 ∧ pairwiseCompatible core B ∧ initialCostFeasible core B

noncomputable def candidateBlocks (core : Finset (Finset (Fin 13))) :
    Finset (Finset (Fin 13)) := by
  classical
  exact allBlocks13.filter (isCandidateBlock core)

theorem mem_candidateBlocks_iff
    (core : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) :
    B ∈ candidateBlocks core ↔ isCandidateBlock core B := by
  classical
  simp [candidateBlocks, mem_allBlocks13]

theorem mem_candidateBlocks_of_size_cost_compatible
    (core : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (h3 : 3 ≤ B.card) (h5 : B.card ≤ 5)
    (hcompat : pairwiseCompatible core B)
    (hcost : initialCostFeasible core B) :
    B ∈ candidateBlocks core := by
  rw [mem_candidateBlocks_iff]
  exact ⟨h3,h5,hcompat,hcost⟩

/-- Pairwise intersection at most one is stable under adding already-compatible blocks. -/
theorem pairwiseCompatible_insert_step
    {W : Finset (Finset (Fin 13))} {B : Finset (Fin 13)}
    (hW : ∀ U ∈ W, ∀ V ∈ W, U ≠ V → (U ∩ V).card ≤ 1)
    (hB : ∀ U ∈ W, (B ∩ U).card ≤ 1) :
    ∀ U ∈ insert B W, ∀ V ∈ insert B W, U ≠ V → (U ∩ V).card ≤ 1 := by
  classical
  intro U hU V hV hne
  rw [Finset.mem_insert] at hU hV
  rcases hU with rfl | hU
  · rcases hV with rfl | hV
    · exact False.elim (hne rfl)
    · exact hB V hV
  · rcases hV with rfl | hV
    · have h := hB U hU
      rw [Finset.inter_comm]
      exact h
    · exact hW U hU V hV hne


/-- Candidate completeness for real large-family extensions: every not-yet-core large block of
a cost-feasible linear family is in the finite anchored candidate space. -/
theorem mem_candidateBlocks_of_large_extension
    (Hlarge core : Finset (Finset (Fin 13))) (hcore : core ⊆ Hlarge)
    (hsize : ∀ a ∈ Hlarge, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlinH : ∀ a ∈ Hlarge, ∀ b ∈ Hlarge, a ≠ b → (a ∩ b).card ≤ 1)
    (hcostH : familyCost Hlarge ≤ 23)
    (B : Finset (Fin 13)) (hBH : B ∈ Hlarge) (hBcore : B ∉ core) :
    B ∈ candidateBlocks core := by
  classical
  have hsB := hsize B hBH
  have hcompat : pairwiseCompatible core B := by
    intro U hU
    have hUH : U ∈ Hlarge := hcore hU
    have hne : B ≠ U := by
      intro hEq
      subst U
      exact hBcore hU
    exact hlinH B hBH U hUH hne
  have hcostB : initialCostFeasible core B := by
    unfold initialCostFeasible familyCost
    have hsuminsert : (∑ x ∈ insert B core, excessCost x) =
        excessCost B + ∑ x ∈ core, excessCost x := by
      rw [Finset.sum_insert hBcore]
    have hinsub : insert B core ⊆ Hlarge := by
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hBH
      · exact hcore hx
    have hleinsert : (∑ x ∈ insert B core, excessCost x) ≤ familyCost Hlarge := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hinsub
      intro x hxH hxnot
      exact Nat.zero_le _
    omega
  exact mem_candidateBlocks_of_size_cost_compatible core B hsB.1 hsB.2 hcompat hcostB

#print axioms E19HighcliqueCandidates.mem_candidateBlocks_of_large_extension

#print axioms E19HighcliqueCandidates.mem_candidateBlocks_of_size_cost_compatible
#print axioms E19HighcliqueCandidates.pairwiseCompatible_insert_step

end E19HighcliqueCandidates
