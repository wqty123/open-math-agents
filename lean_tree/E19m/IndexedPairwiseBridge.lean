import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.FinRange
import Mathlib.Tactic

namespace E19IndexedPairwiseBridge

/-- Static indexed pair coverage: every pair of distinct row indices has linear intersection.
Checking each `i<j` once is enough; no lane-dependent completeness evidence is needed. -/
def IndexedPairwiseLinear (lines : List (Finset (Fin 13))) : Prop :=
  ∀ i j : Fin lines.length, i < j → (lines[i] ∩ lines[j]).card ≤ 1

/-- Indexed pair validation implies the Finset pairwise-linearity condition.
No duplicate-free assumption is required in this direction: duplicate rows only make the
indexed premise stronger than the set-level conclusion. -/
theorem pairwiseLinear_of_indexedPairwiseLinear
    {lines : List (Finset (Fin 13))} (h : IndexedPairwiseLinear lines) :
    ∀ a ∈ lines.toFinset, ∀ b ∈ lines.toFinset, a ≠ b → (a ∩ b).card ≤ 1 := by
  intro a ha b hb hab
  rw [List.mem_toFinset] at ha hb
  rcases List.mem_iff_get.mp ha with ⟨ia,hia⟩
  rcases List.mem_iff_get.mp hb with ⟨ib,hib⟩
  subst hia; subst hib
  have hij : ia ≠ ib := by
    intro heq
    exact hab (congrArg lines.get heq)
  cases lt_or_gt_of_ne hij with
  | inl hlt =>
      exact h ia ib hlt
  | inr hgt =>
      have hbca := h ib ia hgt
      rwa [Finset.inter_comm] at hbca

#print axioms pairwiseLinear_of_indexedPairwiseLinear

end E19IndexedPairwiseBridge
