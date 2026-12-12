import E19m.IndexedInterCountBridge
import E19m.PlaneGeometryBridge

open Finset
open SizeInterMaximality
open E19PlaneGeometry
open E19IndexedInterCountBridge

namespace E19CandidateHitCountBridge

/-- Candidate intersection count computed lane-wise from the hit planes of active rows. -/
def indexedCandidateHitCount (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (cand : Fin 13 → Nat) (lane : Nat) : ℕ :=
  ∑ j : Fin lines.length,
    if (hitPlane (planes j) cand).testBit lane = true then 1 else 0

/-- Bitplane candidate hit count is the list intersection count.  This count is over
all parent rows, including smaller lines; only same-size filtering is deferred to the
maxbase/argmax side. -/
theorem indexedCandidateHitCount_eq_list
    (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (cand : Fin 13 → Nat) (lane : Nat)
    (B : Finset (Fin 13))
    (hplanes : ∀ j : Fin lines.length,
      planeSet (planes j) lane = lines.get j)
    (hcand : planeSet cand lane = B) :
    indexedCandidateHitCount lines planes cand lane =
      ∑ j : Fin lines.length,
        (if Intersects lines[j] B then 1 else 0) := by
  unfold indexedCandidateHitCount
  apply Finset.sum_congr rfl
  intro j _hj
  have hh := hitPlane_correct (planes j) cand lane
  rw [hplanes j, hcand] at hh
  by_cases hhit : Intersects lines[j] B
  · have hb : (hitPlane (planes j) cand).testBit lane = true := hh.mpr hhit
    simp [hb]
    exact hhit
  · have hb : ¬(hitPlane (planes j) cand).testBit lane = true := by
      intro ht
      exact hhit (hh.mp ht)
    simp [hb]
    exact hhit

/-- For duplicate-free active rows and a fresh candidate, the row-indexed hit count is
exactly the Finset `interCount` used as the candidate SI intersection count. -/
theorem indexedCandidateHitCount_eq_interCount
    (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (cand : Fin 13 → Nat) (lane : Nat)
    (B : Finset (Fin 13))
    (hnodup : lines.Nodup) (hfresh : B ∉ lines.toFinset)
    (hplanes : ∀ j : Fin lines.length,
      planeSet (planes j) lane = lines.get j)
    (hcand : planeSet cand lane = B) :
    indexedCandidateHitCount lines planes cand lane =
      interCount lines.toFinset B := by
  rw [indexedCandidateHitCount_eq_list lines planes cand lane B hplanes hcand]
  unfold interCount
  rw [← image_get_eq_toFinset lines]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro j _hj
    have hne : lines[j] ≠ B := by
      intro heq
      exact hfresh (by
        rw [← heq]
        exact List.mem_toFinset.mpr (List.get_mem lines j))
    have hcond : Intersects lines[j] B ↔ (lines[j] ≠ B ∧ Intersects lines[j] B) := by
      constructor
      · exact fun hh => ⟨hne,hh⟩
      · exact fun hh => hh.2
    exact if_congr hcond rfl rfl
  · intro a _ha b _hb hab
    exact hnodup.injective_get hab

#print axioms indexedCandidateHitCount_eq_list
#print axioms indexedCandidateHitCount_eq_interCount

end E19CandidateHitCountBridge
