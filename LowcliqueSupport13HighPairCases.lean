import LowcliqueOnePointExtension

/-!
# Support-thirteen high-pair case split

In support twelve the high-pair vertex may be the r0 one-point vertex.  In support thirteen
that branch is impossible: every vertex lies in the large-block support.  Hence a high-pair
vertex is either r1 (exactly one incident large block) or r2 (exactly two incident triples).
This is the finite case split needed by the enlarged-Hindman/r1 versus exact-five/r2 lanes.
-/

namespace LowcliqueSupport13HighPairCases

open Finset
open scoped Classical
open LowcliqueHighPairLocalCases
open LowcliqueOnePointExtension
open LowcliqueColorableMasterSplit

/-- Support thirteen excludes the r0 branch of the high-pair trichotomy. -/
theorem highPair_support13_r1_or_r2
    (L S : Finset (Finset (Fin 13)))
    (hSL : S ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport13 : (largeSupport L).card = 13)
    {v : Fin 13}
    (hp : 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    (largeRep L v = 1 ∧ 8 ≤ pairDeg L v ∧ pairDeg L v ≤ 10) ∨
    (largeRep L v = 2 ∧ pairDeg L v = 8) := by
  rcases highPairDegree_local_cases L S hSL hsize hle5 hlin hcov hp with hr0 | hr1 | hr2
  · exfalso
    have hsuniv : largeSupport L = (Finset.univ : Finset (Fin 13)) := by
      apply Finset.eq_univ_of_card
      simpa using hsupport13
    have hv : v ∈ largeSupport L := by rw [hsuniv]; exact Finset.mem_univ v
    rw [largeSupport, Finset.mem_biUnion] at hv
    rcases hv with ⟨B, hB, hvB⟩
    have hBinc : B ∈ largeIncident L v := by
      rw [largeIncident, Finset.mem_filter]
      exact ⟨hB, hvB⟩
    have hpos : 0 < largeRep L v := Finset.card_pos.mpr ⟨B, hBinc⟩
    omega
  · exact Or.inl hr1
  · exact Or.inr hr2

/-- In the r1 case, the unique incident large block can be extracted explicitly. -/
theorem exists_largeBlock_of_largeRep_one
    (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (hr : largeRep L v = 1) :
    ∃ B ∈ L, 3 ≤ B.card ∧ v ∈ B ∧ largeIncident L v = {B} := by
  classical
  have hs : ∃ B, largeIncident L v = {B} := Finset.card_eq_one.mp hr
  rcases hs with ⟨B, hB⟩
  have hBin : B ∈ largeIncident L v := by rw [hB]; simp
  rw [largeIncident, Finset.mem_filter] at hBin
  have hL : B ∈ L := (Finset.mem_filter.mp hBin.1).1
  have h3 : 3 ≤ B.card := (Finset.mem_filter.mp hBin.1).2
  exact ⟨B, hL, h3, hBin.2, hB⟩

/-- Packaged r1 consequence: the unique incident large block has size three, four, or five. -/
theorem exists_unique_largeBlock_of_largeRep_one
    (L : Finset (Finset (Fin 13)))
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (v : Fin 13)
    (hr1 : largeRep L v = 1) :
    ∃ B ∈ L, v ∈ B ∧ 3 ≤ B.card ∧ B.card ≤ 5 ∧ largeIncident L v = {B} := by
  obtain ⟨B,hBL,h3,hvB,huniq⟩ := exists_largeBlock_of_largeRep_one L v hr1
  exact ⟨B,hBL,hvB,h3,hle5 B hBL,huniq⟩

#print axioms highPair_support13_r1_or_r2
#print axioms exists_largeBlock_of_largeRep_one
#print axioms exists_unique_largeBlock_of_largeRep_one

end LowcliqueSupport13HighPairCases
