import E19m.PlaneGeometryBridge
import E19m.SIExactKey

open Finset
open E19PlaneGeometry
open E19SIExactKey

namespace E19PlaneICntBridge

/-- Number of lanes in which the represented candidate hits a represented line
of `W`, computed directly from the hit planes. -/
def laneHitCount (W : Fam) (linePlanes : Finset (Fin 13) → Fin 13 → Nat)
    (cand : Fin 13 → Nat) (lane : Nat) : ℕ :=
  ∑ u ∈ W, if (hitPlane (linePlanes u) cand).testBit lane = true then 1 else 0

/-- The bitplane hit count is exactly the size/intersection invariant's
`icnt`, provided the planes represent their mathematical blocks and the
candidate is not already a line of the family. -/
theorem laneHitCount_eq_icnt (W : Fam)
    (linePlanes : Finset (Fin 13) → Fin 13 → Nat) (cand : Fin 13 → Nat)
    (lane : Nat) (B : Finset (Fin 13))
    (hlines : ∀ u ∈ W, planeSet (linePlanes u) lane = u)
    (hcand : planeSet cand lane = B)
    (hnew : B ∉ W) :
    laneHitCount W linePlanes cand lane = icnt W B := by
  unfold laneHitCount icnt
  apply Finset.sum_congr rfl
  intro u hu
  have hne : u ≠ B := by
    intro hub
    subst hub
    exact hnew hu
  have hh := hitPlane_correct (linePlanes u) cand lane
  rw [hlines u hu, hcand] at hh
  by_cases hhit : (u ∩ B).Nonempty
  · have hb : (hitPlane (linePlanes u) cand).testBit lane = true := hh.mpr hhit
    simp [hb, hne, hhit]
  · have hb : ¬(hitPlane (linePlanes u) cand).testBit lane = true := by
      intro ht
      exact hhit (hh.mp ht)
    simp [hb, hne, hhit]

/-- A conflict plane is false exactly when the represented intersection is
linear, i.e. has cardinality at most one. -/
theorem conflictPlane_false_correct (line cand : Fin 13 → Nat) (lane : Nat) :
    (conflictPlane line cand).testBit lane = false ↔
      (planeSet line lane ∩ planeSet cand lane).card ≤ 1 := by
  have ht := conflictPlane_correct line cand lane
  constructor
  · intro hf
    by_contra hle
    have hgt : 1 < (planeSet line lane ∩ planeSet cand lane).card := by omega
    have hb := ht.mpr hgt
    rw [hf] at hb
    contradiction
  · intro hle
    cases hb : (conflictPlane line cand).testBit lane
    · rfl
    · have hgt := ht.mp hb
      omega

/-- Plane encoding of the pairwise-linearity condition of a finite big-line
family. -/
def pairwiseLinearPlanes (W : Fam) (linePlanes : Finset (Fin 13) → Fin 13 → Nat)
    (lane : Nat) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, u ≠ v →
    (conflictPlane (linePlanes u) (linePlanes v)).testBit lane = false

/-- Pairwise conflict planes exactly reflect the mathematical pairwise-at-most-
one intersection condition. -/
theorem pairwiseLinearPlanes_iff (W : Fam)
    (linePlanes : Finset (Fin 13) → Fin 13 → Nat) (lane : Nat)
    (hlines : ∀ u ∈ W, planeSet (linePlanes u) lane = u) :
    pairwiseLinearPlanes W linePlanes lane ↔
      (∀ u ∈ W, ∀ v ∈ W, u ≠ v → (u ∩ v).card ≤ 1) := by
  constructor
  · intro hp u hu v hv hne
    have hpv := hp u hu v hv hne
    have hc := (conflictPlane_false_correct (linePlanes u) (linePlanes v) lane).mp hpv
    rwa [hlines u hu, hlines v hv] at hc
  · intro hm u hu v hv hne
    apply (conflictPlane_false_correct (linePlanes u) (linePlanes v) lane).mpr
    rw [hlines u hu, hlines v hv]
    exact hm u hu v hv hne

/-- OR-plane detecting a forbidden two-point intersection between the candidate
and some existing family line. -/
noncomputable def insertionConflictPlane (W : Fam) (linePlanes : Finset (Fin 13) → Fin 13 → Nat)
    (cand : Fin 13 → Nat) : Nat :=
  foldOr W.toList (fun u => conflictPlane (linePlanes u) cand)

theorem insertionConflictPlane_correct (W : Fam)
    (linePlanes : Finset (Fin 13) → Fin 13 → Nat) (cand : Fin 13 → Nat)
    (lane : Nat) (B : Finset (Fin 13))
    (hlines : ∀ u ∈ W, planeSet (linePlanes u) lane = u)
    (hcand : planeSet cand lane = B) :
    (insertionConflictPlane W linePlanes cand).testBit lane = true ↔
      ∃ u ∈ W, 1 < (u ∩ B).card := by
  unfold insertionConflictPlane
  rw [testBit_foldOr, List.any_eq_true]
  constructor
  · rintro ⟨u, hu, hb⟩
    have huW : u ∈ W := by simpa using hu
    have hc := (conflictPlane_correct (linePlanes u) cand lane).mp hb
    rw [hlines u huW, hcand] at hc
    exact ⟨u, huW, hc⟩
  · rintro ⟨u, huW, hcard⟩
    refine ⟨u, by simp [huW], ?_⟩
    apply (conflictPlane_correct (linePlanes u) cand lane).mpr
    rw [hlines u huW, hcand]
    exact hcard

/-- Therefore a zero insertion-conflict plane exactly means that the candidate
meets every existing line in at most one vertex. -/
theorem insertionConflictPlane_false_correct (W : Fam)
    (linePlanes : Finset (Fin 13) → Fin 13 → Nat) (cand : Fin 13 → Nat)
    (lane : Nat) (B : Finset (Fin 13))
    (hlines : ∀ u ∈ W, planeSet (linePlanes u) lane = u)
    (hcand : planeSet cand lane = B) :
    (insertionConflictPlane W linePlanes cand).testBit lane = false ↔
      ∀ u ∈ W, (u ∩ B).card ≤ 1 := by
  have ht := insertionConflictPlane_correct W linePlanes cand lane B hlines hcand
  constructor
  · intro hf u hu
    by_contra hle
    have hgt : 1 < (u ∩ B).card := by omega
    have hb := ht.mpr ⟨u, hu, hgt⟩
    rw [hf] at hb
    contradiction
  · intro hm
    cases hb : (insertionConflictPlane W linePlanes cand).testBit lane
    · rfl
    · rcases ht.mp hb with ⟨u, hu, hgt⟩
      have hle := hm u hu
      omega

#print axioms laneHitCount_eq_icnt
#print axioms conflictPlane_false_correct
#print axioms pairwiseLinearPlanes_iff
#print axioms insertionConflictPlane_correct
#print axioms insertionConflictPlane_false_correct

end E19PlaneICntBridge
