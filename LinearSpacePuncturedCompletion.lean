import E19m.Mod

/-!
# Punctured completion of a linear space

This file gives the geometric heart of the Hindman residual-family equality.  Deleting a vertex
that is absent from every large block leaves exactly the large blocks plus the uncovered pairs
inside the punctured vertex set.
-/

namespace LinearSpacePuncturedCompletion

open Finset
open scoped Classical

/-- Uncovered pairs inside a vertex set `U`. -/
def pairCompletionIn {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (large : Finset (Finset α)) : Finset (Finset α) :=
  (U.powersetCard 2).filter fun p => ∀ B ∈ large, ¬ p ⊆ B

/-- Large blocks together with their uncovered pairs inside `U`. -/
def completionIn {α : Type*} [Fintype α] [DecidableEq α]
    (U : Finset α) (large : Finset (Finset α)) : Finset (Finset α) :=
  large ∪ pairCompletionIn U large

/-- Residual lines of a linear space after deleting a vertex absent from every large block. -/
theorem residual_eq_completionIn_erase
    {α : Type*} [Fintype α] [DecidableEq α]
    (L : Finset (Finset α)) (v0 : α)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : α, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hlargeavoid : ∀ a ∈ L, 3 ≤ a.card → v0 ∉ a) :
    L.filter (fun A => v0 ∉ A) =
      completionIn (Finset.univ.erase v0) (L.filter fun A => 3 ≤ A.card) := by
  classical
  let U := Finset.univ.erase v0
  let large := L.filter fun A => 3 ≤ A.card
  ext A
  constructor
  · intro hA
    have hAL : A ∈ L := (Finset.mem_filter.mp hA).1
    have hAv0 : v0 ∉ A := (Finset.mem_filter.mp hA).2
    by_cases h3 : 3 ≤ A.card
    · apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨hAL,h3⟩
    · apply Finset.mem_union.mpr
      right
      have hcard2 : A.card = 2 := by
        have hge := hsize A hAL
        omega
      apply Finset.mem_filter.mpr
      constructor
      · rw [Finset.mem_powersetCard]
        constructor
        · intro x hx
          have hxne : x ≠ v0 := by
            intro xv0
            subst x
            exact hAv0 hx
          exact Finset.mem_erase.mpr ⟨hxne, Finset.mem_univ x⟩
        · exact hcard2
      · intro C hC hsub
        have hCL : C ∈ L := (Finset.mem_filter.mp hC).1
        have hC3 : 3 ≤ C.card := (Finset.mem_filter.mp hC).2
        have hne : A ≠ C := by
          intro hAC
          subst C
          omega
        have hinter : A ∩ C = A := by
          exact Finset.inter_eq_left.mpr hsub
        have hcardinter : (A ∩ C).card = 2 := by
          rw [hinter, hcard2]
        have hle := hlin A hAL C hCL hne
        omega
  · intro hA
    rcases Finset.mem_union.mp hA with hl | hp
    · exact Finset.mem_filter.mpr ⟨
        (Finset.mem_filter.mp hl).1,
        hlargeavoid A (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2⟩
    · have hpU : A ⊆ U := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).1
      have hpcard : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
      have hunc : ∀ B ∈ large, ¬ A ⊆ B := (Finset.mem_filter.mp hp).2
      rcases Finset.card_eq_two.mp hpcard with ⟨x,y,hxy,rxy⟩
      have hxU : x ∈ U := hpU (by rw [rxy]; simp)
      have hyU : y ∈ U := hpU (by rw [rxy]; simp)
      have hxv0 : x ≠ v0 := (Finset.mem_erase.mp hxU).1
      have hyv0 : y ≠ v0 := (Finset.mem_erase.mp hyU).1
      rcases hcov x y hxy with ⟨B,hBL,hxB,hyB⟩
      have hBnotlarge : ¬ 3 ≤ B.card := by
        intro hB3
        have hBlarge : B ∈ large := Finset.mem_filter.mpr ⟨hBL,hB3⟩
        have hAsubB : A ⊆ B := by
          intro z hz
          rw [rxy] at hz
          simp [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hxB
          · exact hyB
        exact hunc B hBlarge hAsubB
      have hBcard2 : B.card = 2 := by
        have hge := hsize B hBL
        omega
      have hAB : A = B := by
        rw [rxy]
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact hxB
          · exact hyB
        · have hxyCard : ({x,y} : Finset α).card = 2 := by
            rw [← rxy, hpcard]
          rw [hBcard2, hxyCard]
      have hBA : B = A := hAB.symm
      have hBv0 : v0 ∉ B := by
        intro hv
        rw [hBA, rxy] at hv
        simp at hv
        rcases hv with hv | hv
        · exact hxv0 hv.symm
        · exact hyv0 hv.symm
      have hAL : A ∈ L := by
        rwa [hBA] at hBL
      exact Finset.mem_filter.mpr ⟨hAL, by simpa [hBA] using hBv0⟩

#print axioms residual_eq_completionIn_erase

end LinearSpacePuncturedCompletion
