import SimpleGraphVizing
import HighPairEdge9ColorReduction
import LowcliqueSupport13HighPairCases

/-!
# Vizing instantiation for high-pair pair graphs

The pair graph of a complete support-thirteen r2-only row has maximum degree at most eight.
Vizing's theorem therefore gives a structural nine-edge-coloring, with no finite edge-coloring
certificate scan.
-/

namespace HighPairVizingEdge9

open Finset
open scoped Classical
open LowcliqueHighPairLocalCases
open LowcliqueSupport13HighPairCases
open HighPairEdge9ColorReduction
open Order8LowcliqueOMAAdapter

/-- Vizing's theorem specialized to pair blocks of maximum degree at most eight. -/
theorem pairEdgeColorable9_of_pairDeg_le_eight
    (L : Finset (Finset (Fin 13)))
    (hdeg : ∀ v : Fin 13, pairDeg L v ≤ 8) :
    PairEdgeColorable9 L := by
  classical
  have h2 : ∀ e ∈ pairBlocks L, e.card = 2 := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hdegE : ∀ v : Fin 13, ((pairBlocks L).filter fun e => v ∈ e).card ≤ 8 := by
    intro v
    have heq : (pairBlocks L).filter (fun e => v ∈ e) =
        L.filter (fun e => e.card = 2 ∧ v ∈ e) := by
      ext e
      simp [pairBlocks, and_assoc]
    rw [heq]
    exact hdeg v
  exact vizing_edge_coloring (pairBlocks L) 8 h2 hdegE

/-- No vertex is a high-pair r1 vertex in the full ambient pair graph. -/
def NoFullR1HighPairVertex (L : Finset (Finset (Fin 13))) : Prop :=
  ∀ v : Fin 13, 8 ≤ pairDeg L v → largeRep L v ≠ 1

/-- In a complete support-thirteen family with no full high-pair r1 vertex, every pair degree
is at most eight.  If the degree were nine or more, support coverage forces exactly one incident
large block, hence an r1 vertex. -/
theorem pairDeg_le_eight_of_noFullR1HighPairVertex
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport13 : ((largeBlocks L).biUnion id).card = 13)
    (hnor1 : NoFullR1HighPairVertex L)
    (v : Fin 13) :
    pairDeg L v ≤ 8 := by
  by_contra hnot
  have hp9 : 9 ≤ pairDeg L v := by omega
  have hcap := pairDeg_add_two_mul_largeRep_le_twelve L hsize hlin hcov v
  have hrep_le : largeRep L v ≤ 1 := by omega
  have hsuniv : (largeBlocks L).biUnion id = (Finset.univ : Finset (Fin 13)) := by
    apply Finset.eq_univ_of_card
    simpa using hsupport13
  have hvsup : v ∈ (largeBlocks L).biUnion id := by
    rw [hsuniv]
    exact Finset.mem_univ v
  rw [Finset.mem_biUnion] at hvsup
  obtain ⟨B,hB,hvB⟩ := hvsup
  have hBL : B ∈ L := (Finset.mem_filter.mp hB).1
  have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
  have hBinc : B ∈ largeIncident L v := by
    rw [largeIncident, Finset.mem_filter]
    exact ⟨Finset.mem_filter.mpr ⟨hBL,hB3⟩, hvB⟩
  have hrep_pos : 0 < largeRep L v := Finset.card_pos.mpr ⟨B,hBinc⟩
  have hrep1 : largeRep L v = 1 := by omega
  exact hnor1 v (by omega) hrep1

/-- Structural edge-nine-coloring for complete support-thirteen families with no full high-pair
r1 vertex. -/
theorem pairEdgeColorable9_of_noFullR1HighPairVertex
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport13 : ((largeBlocks L).biUnion id).card = 13)
    (hnor1 : NoFullR1HighPairVertex L) :
    PairEdgeColorable9 L :=
  pairEdgeColorable9_of_pairDeg_le_eight L
    (pairDeg_le_eight_of_noFullR1HighPairVertex L hsize hlin hcov hsupport13 hnor1)


/-- Complete colorable-four structural closure: large blocks use colors `0,...,3`, while
Vizing colors the pair graph with the disjoint palette `4,...,12`. -/
theorem exists_coloring_of_largeColorable4_noFullR1HighPairVertex
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupport13 : ((largeBlocks L).biUnion id).card = 13)
    (hlarge4 : (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 4)
    (hnor1 : NoFullR1HighPairVertex L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B :=
  exists_coloring_of_largeColorable4_pairEdgeColorable9 L hsize hle5 hlarge4
    (pairEdgeColorable9_of_noFullR1HighPairVertex L hsize hlin hcov hsupport13 hnor1)

#print axioms pairEdgeColorable9_of_pairDeg_le_eight
#print axioms pairDeg_le_eight_of_noFullR1HighPairVertex
#print axioms pairEdgeColorable9_of_noFullR1HighPairVertex
#print axioms exists_coloring_of_largeColorable4_noFullR1HighPairVertex

end HighPairVizingEdge9
