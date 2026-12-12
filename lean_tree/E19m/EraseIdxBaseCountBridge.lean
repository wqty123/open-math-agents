import E19m.IndexedInterCountBridge
import E19m.PlaneGeometryBridge

open Finset
open SizeInterMaximality
open E19PlaneGeometry
open E19IndexedInterCountBridge

namespace E19EraseIdxBaseCountBridge

/-- Base-count input obtained structurally by omitting the self index.
Unlike an inclusive-count-minus-one implementation, no subtraction/borrow bits occur:
the circuit simply never adds the `j=i` intersection plane. -/
def erasedIndexHitCount (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (i : Fin lines.length) (lane : Nat) : ℕ :=
  ∑ j ∈ (Finset.univ.filter fun j : Fin lines.length => j ≠ i),
    if (hitPlane (planes j) (planes i)).testBit lane = true then 1 else 0

/-- The structurally self-erased bitplane count is exactly the indexed intersection count.
No duplicate-freeness is needed here because exclusion is by row index, not by line equality. -/
theorem erasedIndexHitCount_eq_indexedInterCount
    (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (i : Fin lines.length) (lane : Nat)
    (hplanes : ∀ j : Fin lines.length,
      planeSet (planes j) lane = lines.get j) :
    erasedIndexHitCount lines planes i lane = indexedInterCount lines i := by
  unfold erasedIndexHitCount indexedInterCount
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _hj
  by_cases hji : j = i
  · simp [hji]
  · have hh := hitPlane_correct (planes j) (planes i) lane
    rw [hplanes j, hplanes i] at hh
    by_cases hhit : Intersects lines[j] lines[i]
    · have hb : (hitPlane (planes j) (planes i)).testBit lane = true := hh.mpr hhit
      simp [hb, hji]
      exact hhit
    · have hb : ¬(hitPlane (planes j) (planes i)).testBit lane = true := by
        intro ht
        exact hhit (hh.mp ht)
      simp [hb, hji]
      exact hhit

/-- Circuit-facing specification: a correct Boolean counter whose inputs are exactly the
`j≠i` hit planes represents the base intersection count for row `i`.  This is the desired
erase-at-input discipline; it does not use arithmetic self-correction. -/
def CorrectErasedBaseCounter (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (i : Fin lines.length) (lane : Nat) (observed : ℕ) : Prop :=
  observed = erasedIndexHitCount lines planes i lane

theorem correctErasedBaseCounter_eq_indexedInterCount
    (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (i : Fin lines.length) (lane : Nat) (observed : ℕ)
    (hplanes : ∀ j : Fin lines.length,
      planeSet (planes j) lane = lines.get j)
    (hcounter : CorrectErasedBaseCounter lines planes i lane observed) :
    observed = indexedInterCount lines i := by
  rw [hcounter, erasedIndexHitCount_eq_indexedInterCount lines planes i lane hplanes]

#print axioms erasedIndexHitCount_eq_indexedInterCount
#print axioms correctErasedBaseCounter_eq_indexedInterCount

end E19EraseIdxBaseCountBridge
