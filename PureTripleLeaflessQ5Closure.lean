import HighPairMaximalMatching

/-!
# q-five closure of pure-triple leafless support-full cores

This file instantiates the maximal-matching Fournier overlap theorem with the exact
pure-triple degree arithmetic `pairDeg + 2r = 12`.
-/

namespace PureTripleLeaflessQ5Closure

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open LowcliqueColorableMasterSplit
open LowcliqueHighPairLocalCases
open LowcliqueCriticalOrHighPairDichotomy
open HighPairListEdgeColorReduction
open HighPairMaximalMatching

/-- In a pure-triple large-block family, the large excess at a vertex is exactly twice its
large replication number. -/
theorem largeExcess_eq_two_mul_largeRep_of_pureTriple
    (L : Finset (Finset (Fin 13)))
    (hpure : ∀ B ∈ L, 3 ≤ B.card → B.card = 3)
    (v : Fin 13) :
    largeExcess L v = 2 * largeRep L v := by
  classical
  rw [largeExcess, largeRep]
  calc
    ∑ B ∈ largeIncident L v, (B.card - 1) = ∑ B ∈ largeIncident L v, 2 := by
      apply Finset.sum_congr rfl
      intro B hB
      have hBL : B ∈ L := by
        have h1 := (Finset.mem_filter.mp hB).1
        exact (Finset.mem_filter.mp h1).1
      have hB3le : 3 ≤ B.card := by
        have h1 := (Finset.mem_filter.mp hB).1
        exact (Finset.mem_filter.mp h1).2
      have hB3 : B.card = 3 := hpure B hBL hB3le
      omega
    _ = 2 * (largeIncident L v).card := by
      rw [Finset.sum_const]
      simp [mul_comm]

/-- Exact pure-triple degree identity `pairDeg + 2r = 12`. -/
theorem pairDeg_add_two_mul_largeRep_eq_twelve_of_pureTriple
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hpure : ∀ B ∈ L, 3 ≤ B.card → B.card = 3)
    (v : Fin 13) :
    pairDeg L v + 2 * largeRep L v = 12 := by
  classical
  have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
  have hid : pairDeg L v + largeExcess L v = 12 := by
    simpa [pairDeg, largeExcess, largeIncident] using hid0
  rw [largeExcess_eq_two_mul_largeRep_of_pureTriple L hpure v] at hid
  exact hid

/-- Support-full leafless pure-triple vertices have replication at least two. -/
theorem two_le_largeRep_of_supportfull_leafless
    (L : Finset (Finset (Fin 13))) (v : Fin 13)
    (hsupport : 0 < largeRep L v)
    (hleafless : largeRep L v ≠ 1) :
    2 ≤ largeRep L v := by
  omega

/-- Pair-degree is at most eight in a support-full leafless pure-triple core. -/
theorem pairDeg_le_eight_of_pureTriple_supportfull_leafless
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hpure : ∀ B ∈ L, 3 ≤ B.card → B.card = 3)
    (hsupport : ∀ v : Fin 13, 0 < largeRep L v)
    (hleafless : ∀ v : Fin 13, largeRep L v ≠ 1)
    (v : Fin 13) :
    pairDeg L v ≤ 8 := by
  classical
  have hid := pairDeg_add_two_mul_largeRep_eq_twelve_of_pureTriple
    L hsize hlin hcov hpure v
  have hr := two_le_largeRep_of_supportfull_leafless L v (hsupport v) (hleafless v)
  omega

/-- A degree-eight pair vertex in a pure-triple core has exactly two incident triples. -/
theorem largeRep_eq_two_of_pureTriple_pairDeg_eq_eight
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hpure : ∀ B ∈ L, 3 ≤ B.card → B.card = 3)
    {v : Fin 13}
    (hpd : pairDeg L v = 8) :
    largeRep L v = 2 := by
  classical
  have hid := pairDeg_add_two_mul_largeRep_eq_twelve_of_pureTriple
    L hsize hlin hcov hpure v
  omega

/-- Structural closure of every five-shadow-colorable pure-triple support-full leafless core. -/
theorem exists_coloring_pureTriple_leafless_supportfull_of_largeColorable5
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hpure : ∀ B ∈ L, 3 ≤ B.card → B.card = 3)
    (hsupport : ∀ v : Fin 13, 0 < largeRep L v)
    (hleafless : ∀ v : Fin 13, largeRep L v ≠ 1)
    (hlarge5 : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨c5,hc5⟩ :=
    (colorable5_finsetBlockIntersectionGraph_iff_exists_coloring (largeBlocks L)).mp hlarge5
  have hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8 :=
    pairDeg_le_eight_of_pureTriple_supportfull_leafless
      L hsize hlin hcov hpure hsupport hleafless
  have hrep : ∀ v : Fin 13, v ∈ highPairVertices L →
      (largeIncident L v).card ≤ 2 := by
    intro v hv
    have hpd : pairDeg L v = 8 := by
      have hv' := hv
      simp [highPairVertices] at hv'
      exact hv'
    have hr2 := largeRep_eq_two_of_pureTriple_pairDeg_eq_eight
      L hsize hlin hcov hpure hpd
    rw [largeRep] at hr2
    omega
  exact exists_coloring_of_large5_highPair_largeIncident_le_two
    L hsize hle5 c5 hc5 hdeg hrep

#print axioms pairDeg_add_two_mul_largeRep_eq_twelve_of_pureTriple
#print axioms pairDeg_le_eight_of_pureTriple_supportfull_leafless
#print axioms largeRep_eq_two_of_pureTriple_pairDeg_eq_eight
#print axioms exists_coloring_pureTriple_leafless_supportfull_of_largeColorable5

end PureTripleLeaflessQ5Closure
