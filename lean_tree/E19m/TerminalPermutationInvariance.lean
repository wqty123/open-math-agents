import E19m.TerminalColoringBridge
import E19m.PermutationInvariance

/-!
Permutation invariance of terminal certificate colorings.

This is the representative-case to transported-case transfer layer: a terminal certificate
for a canonical representative family induces a terminal certificate for every vertex-permutation
image of that family, with no reliance on canonicalization internals.
-/

namespace E19TerminalPermutationInvariance

open Finset
open E19TerminalColoringBridge
open E19PermutationInvariance

theorem map_symm_map_eq_self {n : ℕ} (e : Fin n ≃ Fin n) (A : Finset (Fin n)) :
    (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
  ext x
  simp

theorem map_map_symm_eq_self {n : ℕ} (e : Fin n ≃ Fin n) (A : Finset (Fin n)) :
    (A.map e.symm.toEmbedding).map e.toEmbedding = A := by
  ext x
  simp

theorem img_intersect_preimage_eq {n : ℕ} (e : Fin n ≃ Fin n)
    (X U : Finset (Fin n)) :
    (((X.map e.symm.toEmbedding) ∩ U).map e.toEmbedding) =
      X ∩ U.map e.toEmbedding := by
  ext x
  simp

/-- Eligibility pulls back along a vertex permutation.  This covers both large member blocks
and pair edges linear against the transported large family. -/
theorem eligibleLike_preimage_of_img (e : Fin 13 ≃ Fin 13)
    (F : Finset (Finset (Fin 13))) (X : Finset (Fin 13))
    (hX : eligibleLike (imgFamily e F) X) :
    eligibleLike F (X.map e.symm.toEmbedding) := by
  rcases hX with hmem | ⟨hcard2, hlin⟩
  · rw [imgFamily, Finset.mem_image] at hmem
    obtain ⟨A, hA, hXeq⟩ := hmem
    subst hXeq
    rw [map_symm_map_eq_self]
    exact Or.inl hA
  · refine Or.inr ⟨?_, ?_⟩
    · rw [Finset.card_map, hcard2]
    · intro U hU
      have hU' : U.map e.toEmbedding ∈ imgFamily e F := by
        rw [imgFamily, Finset.mem_image]
        exact ⟨U, hU, rfl⟩
      have hle := hlin (U.map e.toEmbedding) hU'
      have heq := img_intersect_preimage_eq e X U
      have hcard := congrArg Finset.card heq
      rw [Finset.card_map] at hcard
      omega

/-- Terminal-certificate colorings are invariant under vertex permutations.  Given a coloring
of the representative family `F`, the coloring of its image is defined by pulling each block
back along `e.symm`. -/
theorem terminalCertificateColoring_imgFamily (e : Fin 13 ≃ Fin 13)
    (F : Finset (Finset (Fin 13)))
    (hcert : TerminalCertificateColoring F) :
    TerminalCertificateColoring (imgFamily e F) := by
  obtain ⟨c0, hc0⟩ := hcert
  refine ⟨fun X => c0 (X.map e.symm.toEmbedding), ?_⟩
  intro X Y hX hY hne hmeet
  apply hc0
  · exact eligibleLike_preimage_of_img e F X hX
  · exact eligibleLike_preimage_of_img e F Y hY
  · intro hEq
    apply hne
    have hsame := congrArg (fun A => A.map e.toEmbedding) hEq
    rw [map_map_symm_eq_self, map_map_symm_eq_self] at hsame
    exact hsame
  · let X0 := X.map e.symm.toEmbedding
    let Y0 := Y.map e.symm.toEmbedding
    have hforward : ((X0.map e.toEmbedding) ∩ (Y0.map e.toEmbedding)).Nonempty := by
      dsimp [X0, Y0]
      rw [map_map_symm_eq_self, map_map_symm_eq_self]
      exact hmeet
    exact (nonempty_inter_img_iff e).mp hforward

/-- The transported terminal certificate immediately specializes back to an ambient exact-cover
proper coloring through the terminal bridge. -/
theorem coverProperColoring_of_transported_terminalCertificate
    (L Hrep : Finset (Finset (Fin 13))) (e : Fin 13 ≃ Fin 13)
    (hHimg : imgFamily e Hrep = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcertRep : TerminalCertificateColoring Hrep) :
    CoverProperColoring L := by
  have hcertImg := terminalCertificateColoring_imgFamily e Hrep hcertRep
  rw [hHimg] at hcertImg
  exact coverProperColoring_of_terminalCertificate L (L.filter fun b => 3 ≤ b.card)
    rfl hsize hlin hcertImg

#print axioms terminalCertificateColoring_imgFamily
#print axioms coverProperColoring_of_transported_terminalCertificate

end E19TerminalPermutationInvariance
