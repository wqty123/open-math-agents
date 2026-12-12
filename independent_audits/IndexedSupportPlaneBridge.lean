import E19m.PlaneGeometryBridge
import Mathlib.Data.Finset.Union

open Finset
open E19PlaneGeometry

namespace E19IndexedSupportPlaneBridge

/-- Vertex-incidence plane of the union/support of all active rows. -/
def indexedSupportPlane {n : ℕ} (planes : Fin n → Fin 13 → Nat) (x : Fin 13) : Nat :=
  foldOr (List.finRange n) (fun i => planes i x)

theorem planeSet_indexedSupportPlane {n : ℕ}
    (planes : Fin n → Fin 13 → Nat) (lane : Nat) :
    planeSet (indexedSupportPlane planes) lane =
      Finset.univ.biUnion (fun i : Fin n => planeSet (planes i) lane) := by
  ext x
  rw [mem_planeSet]
  unfold indexedSupportPlane
  rw [testBit_foldOr, List.any_eq_true]
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,_hi,hb⟩
    exact ⟨i,(mem_planeSet _ _ _).mpr hb⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,List.mem_finRange i,(mem_planeSet _ _ _).mp hi⟩

/-- Support plane for an indexed row list, using decoded mathematical lines. -/
def listSupport (lines : List (Finset (Fin 13))) : Finset (Fin 13) :=
  lines.toFinset.biUnion id

theorem indexedSupportPlane_eq_listSupport
    (lines : List (Finset (Fin 13)))
    (planes : Fin lines.length → Fin 13 → Nat) (lane : Nat)
    (hplanes : ∀ i : Fin lines.length,
      planeSet (planes i) lane = lines.get i) :
    planeSet (indexedSupportPlane planes) lane = listSupport lines := by
  rw [planeSet_indexedSupportPlane]
  unfold listSupport
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
  constructor
  · rintro ⟨i,hx⟩
    rw [hplanes i] at hx
    exact ⟨lines.get i, List.get_mem lines i, hx⟩
  · rintro ⟨u,hu,hx⟩
    rcases List.mem_iff_get.mp hu with ⟨i,hiu⟩
    subst hiu
    exact ⟨i,by rwa [hplanes i]⟩

#print axioms planeSet_indexedSupportPlane
#print axioms indexedSupportPlane_eq_listSupport

end E19IndexedSupportPlaneBridge
