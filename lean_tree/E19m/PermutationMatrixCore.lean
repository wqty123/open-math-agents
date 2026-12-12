import E19m.PlanePermutationBridge
import Mathlib.Data.Fintype.EquivFin

/-!
Lane-wise permutation-matrix validation.

This module turns width-parallel one-hot validations of a 13×13 bitplane matrix into
an actual equivalence for each lane.  It is the lightweight interface needed by mixed
reference-edge batches: the artifact may validate row/column planes once bitwise, then
use a lane-dependent equivalence without carrying a scalar permutation oracle through
the semantic coverage proof.
-/

namespace E19PermutationMatrixCore

open E19PlaneGeometry
open E19PlanePermutationBridge

/-- Every row has at least one set output bit at every lane in `ones`. -/
def rowCoveredPlanes (peq : Fin 13 → Fin 13 → Nat) (ones : Nat) : Prop :=
  ∀ x : Fin 13, foldOr vertices13 (peq x) = ones

/-- Distinct output entries in the same row are lane-disjoint. -/
def rowDisjointPlanes (peq : Fin 13 → Fin 13 → Nat) : Prop :=
  ∀ x y z : Fin 13, y ≠ z → Nat.land (peq x y) (peq x z) = 0

/-- Every output column has at least one set input bit at every lane in `ones`. -/
def columnCoveredPlanes (peq : Fin 13 → Fin 13 → Nat) (ones : Nat) : Prop :=
  ∀ y : Fin 13, foldOr vertices13 (fun x => peq x y) = ones

/-- Distinct input entries in the same output column are lane-disjoint. -/
def columnDisjointPlanes (peq : Fin 13 → Fin 13 → Nat) : Prop :=
  ∀ y x z : Fin 13, x ≠ z → Nat.land (peq x y) (peq z y) = 0

theorem row_exists_of_covered (peq : Fin 13 → Fin 13 → Nat) (ones lane : Nat)
    (hones : ones.testBit lane = true) (hcov : rowCoveredPlanes peq ones) (x : Fin 13) :
    ∃ y : Fin 13, (peq x y).testBit lane = true := by
  have hplane := congrArg (fun n : Nat => n.testBit lane) (hcov x)
  rw [testBit_foldOr, hones] at hplane
  rw [List.any_eq_true] at hplane
  rcases hplane with ⟨y, _hmem, hbit⟩
  exact ⟨y, hbit⟩

theorem column_exists_of_covered (peq : Fin 13 → Fin 13 → Nat) (ones lane : Nat)
    (hones : ones.testBit lane = true) (hcov : columnCoveredPlanes peq ones) (y : Fin 13) :
    ∃ x : Fin 13, (peq x y).testBit lane = true := by
  have hplane := congrArg (fun n : Nat => n.testBit lane) (hcov y)
  rw [testBit_foldOr, hones] at hplane
  rw [List.any_eq_true] at hplane
  rcases hplane with ⟨x, _hmem, hbit⟩
  exact ⟨x, hbit⟩

theorem no_overlap_of_zero {a b lane : Nat} (h : Nat.land a b = 0) :
    ¬ ((a.testBit lane = true) ∧ (b.testBit lane = true)) := by
  intro hboth
  have hbit : (Nat.land a b).testBit lane = true := by
    change ((a &&& b).testBit lane) = true
    rw [Nat.testBit_land]
    exact Bool.and_eq_true_iff.mpr hboth
  rw [h] at hbit
  simp at hbit

/-- Lane-local permutation matrix facts, in function form. -/
structure PermutationMatrixFactsAt (peq : Fin 13 → Fin 13 → Nat) (lane : Nat) : Prop where
  rowExists : ∀ x : Fin 13, ∃ y : Fin 13, (peq x y).testBit lane = true
  rowUnique : ∀ x y z : Fin 13,
    (peq x y).testBit lane = true → (peq x z).testBit lane = true → y = z
  columnUnique : ∀ y x z : Fin 13,
    (peq x y).testBit lane = true → (peq z y).testBit lane = true → x = z

/-- Construct the lane-dependent equivalence encoded by a permutation matrix. -/
noncomputable def equivOfMatrixAt (peq : Fin 13 → Fin 13 → Nat) (lane : Nat)
    (h : PermutationMatrixFactsAt peq lane) : Fin 13 ≃ Fin 13 := by
  classical
  let f : Fin 13 → Fin 13 := fun x => Classical.choose (h.rowExists x)
  have hf : ∀ x : Fin 13, (peq x (f x)).testBit lane = true :=
    fun x => Classical.choose_spec (h.rowExists x)
  have hinj : Function.Injective f := by
    intro x z hxz
    have hz' : (peq z (f x)).testBit lane = true := by
      have hz := hf z
      rwa [← hxz] at hz
    exact h.columnUnique (f x) x z (hf x) hz'
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem equivOfMatrixAt_correct (peq : Fin 13 → Fin 13 → Nat) (lane : Nat)
    (h : PermutationMatrixFactsAt peq lane) :
    PermPlanesAt peq lane (equivOfMatrixAt peq lane h) := by
  classical
  intro x y
  let f : Fin 13 → Fin 13 := fun x => Classical.choose (h.rowExists x)
  have hf : ∀ x : Fin 13, (peq x (f x)).testBit lane = true :=
    fun x => Classical.choose_spec (h.rowExists x)
  have happly : equivOfMatrixAt peq lane h x = f x := rfl
  constructor
  · intro hbit
    have hyfx : y = f x := h.rowUnique x y (f x) hbit (hf x)
    rw [happly, ← hyfx]
  · intro hEq
    have hfx : y = f x := by
      rw [← hEq, happly]
    rw [hfx]
    exact hf x

/-- Bitwise row/column validations imply the semantic permutation-matrix facts. -/
theorem matrixFactsAt_of_planes (peq : Fin 13 → Fin 13 → Nat) (ones lane : Nat)
    (hones : ones.testBit lane = true)
    (hrowcov : rowCoveredPlanes peq ones)
    (hrowdis : rowDisjointPlanes peq)
    (hcoldis : columnDisjointPlanes peq) :
    PermutationMatrixFactsAt peq lane := by
  refine ⟨?_, ?_, ?_⟩
  · exact row_exists_of_covered peq ones lane hones hrowcov
  · intro x y z hy hz
    by_contra hne
    exact no_overlap_of_zero (hrowdis x y z hne) ⟨hy, hz⟩
  · intro y x z hx hz
    by_contra hne
    exact no_overlap_of_zero (hcoldis y x z hne) ⟨hx, hz⟩

/-- Width-parallel validation yields a lane-local exact permutation-plane certificate. -/
theorem permPlanesAt_of_validatedPlanes (peq : Fin 13 → Fin 13 → Nat) (ones lane : Nat)
    (hones : ones.testBit lane = true)
    (hrowcov : rowCoveredPlanes peq ones)
    (hrowdis : rowDisjointPlanes peq)
    (hcoldis : columnDisjointPlanes peq) :
    PermPlanesAt peq lane (equivOfMatrixAt peq lane
      (matrixFactsAt_of_planes peq ones lane hones hrowcov hrowdis hcoldis)) :=
  equivOfMatrixAt_correct peq lane _

#print axioms permPlanesAt_of_validatedPlanes

end E19PermutationMatrixCore
