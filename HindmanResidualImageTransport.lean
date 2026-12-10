import HindmanStarPairTransport
import LinearSpacePuncturedCompletion

/-!
# Residual-image transport for Hindman certificates

This file connects the geometric punctured completion with the image-level residual family used
by the Hindman certificate glue.  The remaining certificate-specific input is the equality of the
embedded punctured completion with the certificate completion family.
-/

namespace HindmanResidualImageTransport

open Finset
open scoped Classical
open LinearSpacePuncturedCompletion
open HindmanStarPairTransport

/-- Filtering out the missing vertex commutes with injective positive-natural embedding. -/
theorem image_filter_not_missing_eq_filter_image_not13
    (L : Finset (Finset (Fin 13))) (e : Fin 13 ↪ ℕ) (v0 : Fin 13)
    (hnew : e v0 = 13) :
    (L.filter (fun A => v0 ∉ A)).image (Finset.map e) =
      (L.image (Finset.map e)).filter (fun A => 13 ∉ A) := by
  classical
  ext A
  constructor
  · intro hA
    rcases Finset.mem_image.mp hA with ⟨B,hB,rfl⟩
    have hBL : B ∈ L := (Finset.mem_filter.mp hB).1
    have hBv0 : v0 ∉ B := (Finset.mem_filter.mp hB).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨B,hBL,rfl⟩
    · intro h13
      rw [Finset.mem_map] at h13
      rcases h13 with ⟨v,hvB,hve⟩
      have hvv0 : v = v0 := e.injective (by rw [hve,hnew])
      subst v
      exact hBv0 hvB
  · intro hA
    have hAimg : A ∈ L.image (Finset.map e) := (Finset.mem_filter.mp hA).1
    have hA13 : 13 ∉ A := (Finset.mem_filter.mp hA).2
    rcases Finset.mem_image.mp hAimg with ⟨B,hBL,rfl⟩
    have hBv0 : v0 ∉ B := by
      intro hv0
      have h13 : 13 ∈ B.map e := by
        rw [Finset.mem_map]
        exact ⟨v0,hv0,hnew⟩
      exact hA13 h13
    exact Finset.mem_image.mpr ⟨B, Finset.mem_filter.mpr ⟨hBL,hBv0⟩, rfl⟩

/-- If the embedded punctured completion agrees with the certified natural completion family,
then the exact image-level residual hypothesis of the Hindman glue holds. -/
theorem image_residual_eq_natCompletion_of_embedded_completion
    (L : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hlargeavoid : ∀ a ∈ L, 3 ≤ a.card → v0 ∉ a)
    (hnew : σ v0 = 12)
    (blocks : List Nat)
    (hcomplete :
      (completionIn (Finset.univ.erase v0) (L.filter fun A => 3 ≤ A.card)).image
        (Finset.map (embeddingOfEquiv σ)) =
        SplitCertificateNatTransport.natCompletionFamily blocks) :
    (L.image (Finset.map (embeddingOfEquiv σ))).filter (fun A => 13 ∉ A) =
      SplitCertificateNatTransport.natCompletionFamily blocks := by
  classical
  let e := embeddingOfEquiv σ
  have henew : e v0 = 13 := by
    change (σ v0).val + 1 = 13
    have hv0val : (σ v0).val = 12 := congrArg Fin.val hnew
    omega
  rw [← image_filter_not_missing_eq_filter_image_not13 L e v0 henew]
  rw [residual_eq_completionIn_erase L v0 hsize hlin hcov hlargeavoid]
  exact hcomplete

#print axioms image_residual_eq_natCompletion_of_embedded_completion

/-- Fully packaged one-row Hindman certificate transport.  The only row-specific geometric input
left is equality between the embedded punctured completion and the certificate completion family. -/
theorem exists_fin13SubtypeColoring_of_certificate_of_embedded_completion
    (L : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hlargeavoid : ∀ a ∈ L, 3 ≤ a.card → v0 ∉ a)
    (hnew : σ v0 = 12)
    (blocks colors : List Nat)
    (hcert : SplitCert.splitCertificateOK 12 12 blocks colors = true)
    (hcomplete :
      (completionIn (Finset.univ.erase v0) (L.filter fun A => 3 ≤ A.card)).image
        (Finset.map (embeddingOfEquiv σ)) =
        SplitCertificateNatTransport.natCompletionFamily blocks) :
    ∃ d : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  exact HindmanStarPairTransport.exists_fin13SubtypeColoring_of_certificate_of_missing_large_vertex
    L σ v0 hsize hlargeavoid hnew blocks colors hcert
    (image_residual_eq_natCompletion_of_embedded_completion
      L σ v0 hsize hlin hcov hlargeavoid hnew blocks hcomplete)

#print axioms exists_fin13SubtypeColoring_of_certificate_of_embedded_completion

end HindmanResidualImageTransport
