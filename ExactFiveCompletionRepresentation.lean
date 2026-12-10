import ExactFiveCertificateSoundness
import SplitCertificateCompletionRepresentation

/-!
# Exact-five completion representation

A complete linear family is exactly its large blocks plus the uncovered pair lines.  This file
connects that geometric fact to the mask-level `exactFiveFamily` representation used by exact-five
payload certificates.
-/

namespace ExactFiveCompletionRepresentation

open Finset
open scoped Classical
open E19AtomicMask
open SplitCert
open SplitCertSoundness
open ExactFiveCert
open ExactFiveCertSoundness
open LinearSpacePuncturedCompletion
open SplitCertificateCompletionRepresentation

/-- In a complete linear family, every line is either large or an uncovered pair. -/
theorem family_eq_completionIn_univ_large
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e) :
    L = completionIn Finset.univ (L.filter fun A => 3 ≤ A.card) := by
  classical
  let large := L.filter fun A => 3 ≤ A.card
  ext A
  constructor
  · intro hAL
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
        exact ⟨Finset.subset_univ A,hcard2⟩
      · intro C hC hsub
        have hCL : C ∈ L := (Finset.mem_filter.mp hC).1
        have hC3 : 3 ≤ C.card := (Finset.mem_filter.mp hC).2
        have hne : A ≠ C := by
          intro hAC
          subst C
          omega
        have hinter : A ∩ C = A := Finset.inter_eq_left.mpr hsub
        have hcardinter : (A ∩ C).card = 2 := by
          rw [hinter,hcard2]
        have hle := hlin A hAL C hCL hne
        omega
  · intro hA
    rcases Finset.mem_union.mp hA with hl | hp
    · exact (Finset.mem_filter.mp hl).1
    · have hpcard : A.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hp).1).2
      have hunc : ∀ B ∈ large, ¬ A ⊆ B := (Finset.mem_filter.mp hp).2
      rcases Finset.card_eq_two.mp hpcard with ⟨x,y,hxy,rxy⟩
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
        · have hxyCard : ({x,y} : Finset (Fin 13)).card = 2 := by
            rw [← rxy,hpcard]
          rw [hBcard2,hxyCard]
      rw [hAB]
      exact hBL

/-- The exact-five payload family is definitionally the split completion family. -/
theorem exactFiveFamily_eq_completionFamily (blocks : List Nat) :
    exactFiveFamily 13 blocks = completionFamily 13 blocks := by
  rfl

/-- If a row's target masks represent exactly the large blocks of a complete linear family,
then the exact-five payload family is the full family itself. -/
theorem family_eq_exactFiveFamily_of_largeBlocks_representation
    (L : Finset (Finset (Fin 13))) (blocks : List Nat)
    (htarget : blocks.toFinset.image (decode 13) = L.filter fun A => 3 ≤ A.card)
    (hb : blocks.all (· < 2 ^ 13) = true)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e) :
    L = exactFiveFamily 13 blocks := by
  rw [exactFiveFamily_eq_completionFamily,
    completionFamily_eq_completionIn 13 blocks hb, htarget]
  exact family_eq_completionIn_univ_large L hsize hlin hcov


/-- Endpoint-shaped exact-five row theorem: row masks plus a kernel-checked packed certificate
give the required proper subtype coloring whenever the row masks represent exactly the large
blocks of the target family. -/
theorem exists_subtype_coloring_of_packedExactFiveRowCertificate
    (L : Finset (Finset (Fin 13))) (blocks : List Nat) (packedLarge packedPair : Nat)
    (hrow : exactFivePackedKernelCertificateOK blocks packedLarge packedPair = true)
    (htarget : blocks.toFinset.image (decode 13) = L.filter fun A => 3 ≤ A.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  rw [exactFivePackedKernelCertificateOK, Bool.and_eq_true] at hrow
  obtain ⟨hmain, hside⟩ := hrow
  simp only [exactFiveSideOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hside
  obtain ⟨hside3, _hcountpair⟩ := hside
  obtain ⟨hside2, _hpairbound⟩ := hside3
  obtain ⟨hblockbound, _hcountlarge⟩ := hside2
  have hb : blocks.all (· < 2 ^ 13) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact hblockbound
  have hL : L = exactFiveFamily 13 blocks :=
    family_eq_exactFiveFamily_of_largeBlocks_representation L blocks htarget hb hsize hlin hcov
  exact exists_subtype_coloring_of_packedKernelPayload_of_family_eq L blocks
    packedLarge packedPair hL hsize (by
      rw [exactFivePackedKernelCertificateOK, Bool.and_eq_true]
      exact ⟨hmain, by
        simp only [exactFiveSideOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        exact ⟨⟨⟨hblockbound, _hcountlarge⟩, _hpairbound⟩, _hcountpair⟩⟩)

#print axioms exists_subtype_coloring_of_packedExactFiveRowCertificate

#print axioms family_eq_exactFiveFamily_of_largeBlocks_representation

end ExactFiveCompletionRepresentation
