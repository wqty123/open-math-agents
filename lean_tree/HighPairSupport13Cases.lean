import LowcliqueHighPairLocalCases
import LowcliqueOnePointExtension

/-!
# High-pair local cases in support thirteen

Support thirteen excludes the `r=0` case: every vertex lies in the large-block support, hence
every vertex is incident to at least one large block.  A high-pair vertex therefore has exactly
the one-enlarged-line (`r=1`) or two-enlarged-lines (`r=2`) shape.
-/

namespace HighPairSupport13Cases

open Finset
open scoped Classical
open LowcliqueHighPairLocalCases
open LowcliqueColorableMasterSplit
open LowcliqueOnePointExtension

theorem largeRep_pos_of_largeSupport_card13
    (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (hsupport13 : (largeSupport L).card = 13) :
    0 < largeRep L v := by
  classical
  have hEq : largeSupport L = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hsupport13]
    simp
  have hvsupp : v ∈ largeSupport L := by rw [hEq]; simp
  rw [largeSupport, Finset.mem_biUnion] at hvsupp
  obtain ⟨B, hB, hvB⟩ := hvsupp
  have hinc : B ∈ largeIncident L v := by
    rw [largeIncident, Finset.mem_filter]
    exact ⟨hB, hvB⟩
  exact Finset.card_pos.mpr ⟨B, hinc⟩

/-- In support thirteen the high-pair local trichotomy has no `r=0` branch. -/
theorem highPairDegree_support13_cases
    (L S : Finset (Finset (Fin 13)))
    (hSL : S ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport13 : (largeSupport L).card = 13)
    {v : Fin 13}
    (hp : 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    (∃ B : Finset (Fin 13), largeIncident L v = {B} ∧
      ((B.card = 3 ∧ pairDeg L v = 10) ∨
       (B.card = 4 ∧ pairDeg L v = 9) ∨
       (B.card = 5 ∧ pairDeg L v = 8))) ∨
    (∃ B₁ B₂ : Finset (Fin 13), B₁ ≠ B₂ ∧ largeIncident L v = {B₁, B₂} ∧
      B₁.card = 3 ∧ B₂.card = 3 ∧ pairDeg L v = 8) := by
  rcases highPairDegree_local_cases_refined L S hSL hsize hle5 hlin hcov hp with h0 | h1 | h2
  · have hpos := largeRep_pos_of_largeSupport_card13 L v hsupport13
    omega
  · exact Or.inl h1
  · exact Or.inr h2

#print axioms largeRep_pos_of_largeSupport_card13
#print axioms highPairDegree_support13_cases

end HighPairSupport13Cases
