import E19m.IndexedInterCountBridge
import E19m.PlaneGeometryBridge

open Finset
open SizeInterMaximality
open E19PlaneGeometry
open E19IndexedInterCountBridge

namespace E19IndexedInsertionLegalityBridge

/-- OR of candidate-conflict planes over the active row indices. -/
def indexedInsertionConflictPlane (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (cand : Fin 13 → Nat) : Nat :=
  foldOr (List.finRange lines.length)
    (fun j => conflictPlane (planes j) cand)

theorem indexedInsertionConflictPlane_correct
    (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (cand : Fin 13 → Nat) (lane : Nat)
    (B : Finset (Fin 13))
    (hplanes : ∀ j : Fin lines.length,
      planeSet (planes j) lane = lines.get j)
    (hcand : planeSet cand lane = B) :
    (indexedInsertionConflictPlane lines planes cand).testBit lane = true ↔
      ∃ j : Fin lines.length, 1 < (lines.get j ∩ B).card := by
  unfold indexedInsertionConflictPlane
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨j,_hj,hb⟩
    have hc := (conflictPlane_correct (planes j) cand lane).mp hb
    rw [hplanes j, hcand] at hc
    exact ⟨j,hc⟩
  · rintro ⟨j,hcard⟩
    refine ⟨j,List.mem_finRange j,?_⟩
    apply (conflictPlane_correct (planes j) cand lane).mpr
    rw [hplanes j,hcand]
    exact hcard

/-- A false conflict OR exactly reflects that the candidate meets every row in at most
one vertex.  No duplicate-free or pair-list artifact is needed for this direction. -/
theorem indexedInsertionConflictPlane_false_correct
    (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat)
    (cand : Fin 13 → Nat) (lane : Nat)
    (B : Finset (Fin 13))
    (hplanes : ∀ j : Fin lines.length,
      planeSet (planes j) lane = lines.get j)
    (hcand : planeSet cand lane = B) :
    (indexedInsertionConflictPlane lines planes cand).testBit lane = false ↔
      ∀ u ∈ lines.toFinset, (u ∩ B).card ≤ 1 := by
  have ht := indexedInsertionConflictPlane_correct lines planes cand lane B hplanes hcand
  constructor
  · intro hf u hu
    rw [List.mem_toFinset] at hu
    rcases List.mem_iff_get.mp hu with ⟨j,hju⟩
    subst hju
    by_contra hle
    have hgt : 1 < (lines.get j ∩ B).card := by omega
    have hb := ht.mpr ⟨j,hgt⟩
    rw [hf] at hb
    contradiction
  · intro hm
    cases hb : (indexedInsertionConflictPlane lines planes cand).testBit lane
    · rfl
    · rcases ht.mp hb with ⟨j,hgt⟩
      have hu : lines.get j ∈ lines.toFinset := List.mem_toFinset.mpr (List.get_mem lines j)
      have hle := hm _ hu
      omega

#print axioms indexedInsertionConflictPlane_correct
#print axioms indexedInsertionConflictPlane_false_correct

end E19IndexedInsertionLegalityBridge
