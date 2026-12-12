import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Group.Basic
import Mathlib.GroupTheory.Perm.Basic
import SizeInterMaximality

namespace PermutationAction

variable {V : Type} [DecidableEq V]
open SizeInterMaximality

def permLine (π : Equiv.Perm V) (L : Finset V) : Finset V :=
  L.image π

def permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) : Finset (Finset V) :=
  F.image (permLine π)

theorem permLine_injective (π : Equiv.Perm V) : Function.Injective (permLine π) := by
  intro a b h
  unfold permLine at h
  exact (Finset.image_injective π.injective).eq_iff.mp h

theorem mem_permFamily (π : Equiv.Perm V) (F : Finset (Finset V)) (M : Finset V) :
    M ∈ permFamily π F ↔ ∃ m ∈ F, permLine π m = M := by
  simp [permFamily]

theorem permLine_card (π : Equiv.Perm V) (L : Finset V) :
    (permLine π L).card = L.card := by
  unfold permLine
  exact Finset.card_image_of_injective L π.injective

theorem permFamily_insert (π : Equiv.Perm V) (F : Finset (Finset V)) (x : Finset V) :
    permFamily π (insert x F) = insert (permLine π x) (permFamily π F) := by
  simp [permFamily]

theorem permLine_inter (π : Equiv.Perm V) (a b : Finset V) :
    permLine π a ∩ permLine π b = permLine π (a ∩ b) := by
  unfold permLine
  rw [Finset.image_inter a b π.injective]

theorem intersects_permLine_iff (π : Equiv.Perm V) (a b : Finset V) :
    Intersects (permLine π a) (permLine π b) ↔ Intersects a b := by
  unfold Intersects
  rw [permLine_inter]
  constructor
  · intro h
    rcases h with ⟨y, hy⟩
    rw [permLine, Finset.mem_image] at hy
    rcases hy with ⟨x, hx, hxy⟩
    exact ⟨x, hx⟩
  · intro h
    rcases h with ⟨x, hx⟩
    exact ⟨π x, Finset.mem_image_of_mem π hx⟩

theorem interCount_permLine (π : Equiv.Perm V) (F : Finset (Finset V)) (L : Finset V) :
    interCount (permFamily π F) (permLine π L) = interCount F L := by
  unfold interCount permFamily
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro m hm
    have hinj := permLine_injective π
    by_cases hne : m = L
    · subst hne
      simp
    · have hne2 : permLine π m ≠ permLine π L := by
        intro h
        exact hne (hinj h)
      have hi := intersects_permLine_iff π m L
      by_cases hint : Intersects m L
      · have hint2 : Intersects (permLine π m) (permLine π L) := (intersects_permLine_iff π m L).mpr hint
        simp [hne, hne2, hint, hint2]
      · have hint2 : ¬ Intersects (permLine π m) (permLine π L) := by
          intro h
          exact hint ((intersects_permLine_iff π m L).mp h)
        simp [hne, hne2, hint, hint2]
  · intro x hx y hy hxy
    exact permLine_injective π hxy

theorem maximalSI_permLine (π : Equiv.Perm V) (H : Finset (Finset V)) (x : Finset V) :
    MaximalSI H x ↔ MaximalSI (permFamily π H) (permLine π x) := by
  constructor
  · intro hx
    rcases hx with ⟨hxH, hsz, hcnt⟩
    constructor
    · exact Finset.mem_image_of_mem (permLine π) hxH
    constructor
    · intro M hM
      rw [mem_permFamily] at hM
      rcases hM with ⟨m, hm, rfl⟩
      rw [permLine_card, permLine_card]
      exact hsz m hm
    · intro M hM hcard
      rw [mem_permFamily] at hM
      rcases hM with ⟨m, hm, rfl⟩
      rw [interCount_permLine, interCount_permLine]
      apply hcnt m hm
      rw [permLine_card, permLine_card] at hcard
      exact hcard
  · intro hx
    rcases hx with ⟨hxH, hsz, hcnt⟩
    rw [mem_permFamily] at hxH
    rcases hxH with ⟨x0, hx0H, hx0eq⟩
    have hx_eq : x0 = x := permLine_injective π hx0eq
    subst x0
    constructor
    · exact hx0H
    constructor
    · intro m hm
      have hpm : permLine π m ∈ permFamily π H := Finset.mem_image_of_mem (permLine π) hm
      have hz := hsz (permLine π m) hpm
      rw [permLine_card, permLine_card] at hz
      exact hz
    · intro m hm hcard
      have hpm : permLine π m ∈ permFamily π H := Finset.mem_image_of_mem (permLine π) hm
      have hcardp : (permLine π m).card = (permLine π x).card := by
        rw [permLine_card, permLine_card, hcard]
      have hz := hcnt (permLine π m) hpm hcardp
      rw [interCount_permLine, interCount_permLine] at hz
      exact hz

#print axioms interCount_permLine
#print axioms maximalSI_permLine

#print axioms intersects_permLine_iff

theorem permLine_comp (π σ : Equiv.Perm V) (L : Finset V) :
    permLine (π * σ) L = permLine π (permLine σ L) := by
  ext v
  simp [permLine]

theorem permLine_symm_left (π : Equiv.Perm V) (L : Finset V) :
    permLine π (permLine π.symm L) = L := by
  ext v
  simp [permLine]

theorem permLine_symm_right (π : Equiv.Perm V) (L : Finset V) :
    permLine π.symm (permLine π L) = L := by
  ext v
  simp [permLine]

theorem permFamily_comp (π σ : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily (π * σ) F = permFamily π (permFamily σ F) := by
  ext L
  simp [permFamily, permLine_comp]


theorem permLine_one (L : Finset V) : permLine 1 L = L := by
  ext v
  simp [permLine]


theorem permFamily_one (F : Finset (Finset V)) : permFamily 1 F = F := by
  unfold permFamily
  calc
    Finset.image (permLine 1) F = Finset.image id F := by
      apply Finset.image_congr
      intro x hx
      exact permLine_one x
    _ = F := Finset.image_id

theorem permFamily_symm_left (π : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily π (permFamily π.symm F) = F := by
  rw [← permFamily_comp]
  change permFamily (π * π⁻¹) F = F
  rw [mul_inv_cancel]
  rw [permFamily_one]

theorem permFamily_symm_right (π : Equiv.Perm V) (F : Finset (Finset V)) :
    permFamily π.symm (permFamily π F) = F := by
  rw [← permFamily_comp]
  change permFamily (π⁻¹ * π) F = F
  rw [inv_mul_cancel]
  rw [permFamily_one]

#print axioms permFamily_symm_left

end PermutationAction
