import HighPairMaximalMatching

/-!
# q-five closure of support-full leafless cores

The closure uses only the general partner-counting identity `pairDeg + largeExcess = 12`.
In particular it applies to mixed edge sizes three, four, and five, not only pure triples.
-/

namespace LeaflessQ5Closure

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueColorableMasterSplit
open LowcliqueHighPairLocalCases
open LowcliqueCriticalOrHighPairDichotomy
open HighPairMaximalMatching

/-- Each incident large block contributes at least two to the large excess. -/
theorem two_mul_largeRep_le_largeExcess
    (L : Finset (Finset (Fin 13))) (v : Fin 13) :
    2 * largeRep L v ≤ largeExcess L v := by
  classical
  rw [largeExcess, largeRep]
  calc 2 * (largeIncident L v).card = ∑ _B ∈ largeIncident L v, 2 := by
        rw [Finset.sum_const]; simp [mul_comm]
    _ ≤ ∑ B ∈ largeIncident L v, (B.card - 1) := by
        apply Finset.sum_le_sum
        intro B hB
        have h3 : 3 ≤ B.card := by
          have h1 := (Finset.mem_filter.mp hB).1
          exact (Finset.mem_filter.mp h1).2
        omega

/-- General inequality form of the pure-triple degree identity. -/
theorem pairDeg_add_two_mul_largeRep_le_twelve
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    pairDeg L v + 2 * largeRep L v ≤ 12 := by
  classical
  have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
  have hid : pairDeg L v + largeExcess L v = 12 := by
    simpa [pairDeg, largeExcess, largeIncident] using hid0
  have hle := two_mul_largeRep_le_largeExcess L v
  omega

/-- Pair-degree is at most eight in every support-full leafless core, regardless of whether
large edges have size three, four, or five. -/
theorem pairDeg_le_eight_of_supportfull_leafless
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport : ∀ v : Fin 13, 0 < largeRep L v)
    (hleafless : ∀ v : Fin 13, largeRep L v ≠ 1)
    (v : Fin 13) :
    pairDeg L v ≤ 8 := by
  classical
  have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
  have hid : pairDeg L v + largeExcess L v = 12 := by
    simpa [pairDeg, largeExcess, largeIncident] using hid0
  have hlow := two_mul_largeRep_le_largeExcess L v
  have hr : 2 ≤ largeRep L v := by
    have hpos := hsupport v
    have hne := hleafless v
    omega
  omega

/-- A degree-eight pair vertex in a support-full leafless core has exactly two incident large
blocks.  Mixed size-four/five blocks can only lower the pair degree, so equality forces r=2. -/
theorem largeRep_eq_two_of_supportfull_leafless_pairDeg_eq_eight
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport : ∀ v : Fin 13, 0 < largeRep L v)
    (hleafless : ∀ v : Fin 13, largeRep L v ≠ 1)
    {v : Fin 13}
    (hpd : pairDeg L v = 8) :
    largeRep L v = 2 := by
  classical
  have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
  have hid : pairDeg L v + largeExcess L v = 12 := by
    simpa [pairDeg, largeExcess, largeIncident] using hid0
  have hlow := two_mul_largeRep_le_largeExcess L v
  have hrge : 2 ≤ largeRep L v := by
    have hpos := hsupport v
    have hne := hleafless v
    omega
  omega

/-- Structural closure of every five-shadow-colorable support-full leafless core, including
mixed size-three/four/five large lines. -/
theorem exists_coloring_leafless_supportfull_of_largeColorable5
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport : ∀ v : Fin 13, 0 < largeRep L v)
    (hleafless : ∀ v : Fin 13, largeRep L v ≠ 1)
    (hlarge5 : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨c5,hc5⟩ :=
    (colorable5_finsetBlockIntersectionGraph_iff_exists_coloring (largeBlocks L)).mp hlarge5
  have hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8 :=
    pairDeg_le_eight_of_supportfull_leafless
      L hsize hlin hcov hsupport hleafless
  have hrep : ∀ v : Fin 13, v ∈ highPairVertices L →
      (largeIncident L v).card ≤ 2 := by
    intro v hv
    have hpd : pairDeg L v = 8 := by
      simp [highPairVertices] at hv
      exact hv
    have hr2 := largeRep_eq_two_of_supportfull_leafless_pairDeg_eq_eight
      L hsize hlin hcov hsupport hleafless hpd
    rw [largeRep] at hr2
    omega
  exact exists_coloring_of_large5_highPair_largeIncident_le_two
    L hsize hle5 c5 hc5 hdeg hrep

#print axioms two_mul_largeRep_le_largeExcess
#print axioms pairDeg_le_eight_of_supportfull_leafless
#print axioms largeRep_eq_two_of_supportfull_leafless_pairDeg_eq_eight
#print axioms exists_coloring_leafless_supportfull_of_largeColorable5

end LeaflessQ5Closure
