import ExactFiveCompletionRepresentation
import Fin13ImageColoringTransport
import CompletionMapCommute

/-!
# Exact-five row transport across vertex relabeling

The canonical large-block census stores one representative per vertex-isomorphism class.  An exact-five
row therefore need not equal the target large blocks literally: it is enough that it be their image under
a vertex permutation.  This file closes that isomorphism transport without enumerating labelings.
-/

namespace ExactFiveIsomorphicRowTransport

open Finset
open scoped Classical
open E19AtomicMask
open SplitCert
open ExactFiveCertSoundness
open ExactFiveCompletionRepresentation
open LinearSpacePuncturedCompletion
open SplitCertificateCompletionRepresentation

theorem exactFiveFamily_eq_image_of_largeBlocks_image
    (L : Finset (Finset (Fin 13))) (blocks : List Nat) (σ : Fin 13 ≃ Fin 13)
    (hb : blocks.all (· < 2 ^ 13) = true)
    (htarget : blocks.toFinset.image (decode 13) =
      (L.filter fun A => 3 ≤ A.card).image (Finset.map σ.toEmbedding))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e) :
    exactFiveFamily 13 blocks = L.image (Finset.map σ.toEmbedding) := by
  rw [exactFiveFamily_eq_completionFamily,
    completionFamily_eq_completionIn 13 blocks hb, htarget]
  rw [← Finset.map_univ_equiv σ]
  rw [CompletionMapCommute.completionIn_map]
  rw [← family_eq_completionIn_univ_large L hsize hlin hcov]

/-- Endpoint-shaped exact-five theorem for a canonical row representative: the decoded row masks
only need to represent the target large blocks up to the explicit vertex permutation `σ`. -/
theorem exists_subtype_coloring_of_isomorphicPackedExactFiveRowCertificate
    (L : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13)
    (blocks : List Nat) (packedLarge packedPair : Nat)
    (hrow : exactFivePackedKernelCertificateOK blocks packedLarge packedPair = true)
    (htarget : blocks.toFinset.image (decode 13) =
      (L.filter fun A => 3 ≤ A.card).image (Finset.map σ.toEmbedding))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B →
      (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  rw [exactFivePackedKernelCertificateOK, Bool.and_eq_true] at hrow
  obtain ⟨hmain, hside⟩ := hrow
  simp only [exactFiveSideOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hside
  obtain ⟨hside3, hcountpair⟩ := hside
  obtain ⟨hside2, hpairbound⟩ := hside3
  obtain ⟨hblockbound, hcountlarge⟩ := hside2
  have hb : blocks.all (· < 2 ^ 13) = true := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact hblockbound
  have hcanonical : exactFiveFamily 13 blocks = L.image (Finset.map σ.toEmbedding) :=
    exactFiveFamily_eq_image_of_largeBlocks_image L blocks σ hb htarget hsize hlin hcov
  have hsizeCanonical : ∀ a ∈ exactFiveFamily 13 blocks, 2 ≤ a.card := by
    intro a ha
    rw [hcanonical] at ha
    rcases Finset.mem_image.mp ha with ⟨A,hA,rfl⟩
    rw [Finset.card_map]
    exact hsize A hA
  have hrowfull : exactFivePackedKernelCertificateOK blocks packedLarge packedPair = true := by
    rw [exactFivePackedKernelCertificateOK, Bool.and_eq_true]
    exact ⟨hmain, by
      simp only [exactFiveSideOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      exact ⟨⟨⟨hblockbound, hcountlarge⟩, hpairbound⟩, hcountpair⟩⟩
  obtain ⟨c0,hproper0⟩ :=
    exists_subtype_coloring_of_packedKernelPayload_of_family_eq
      (exactFiveFamily 13 blocks) blocks packedLarge packedPair rfl hsizeCanonical hrowfull
  exact Fin13ImageColoringTransport.exists_fin13SubtypeColoring_of_imageSubtypeColoring
    L (exactFiveFamily 13 blocks) σ.toEmbedding hcanonical.symm c0 hproper0

#print axioms exactFiveFamily_eq_image_of_largeBlocks_image
#print axioms exists_subtype_coloring_of_isomorphicPackedExactFiveRowCertificate

end ExactFiveIsomorphicRowTransport
