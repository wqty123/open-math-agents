import HindmanStarPairTransport
import SplitCertificateNatTransport

/-!
Finite `Fin 12` coordinates for the punctured support of a permutation taking `v0` to
position `12`.  This is the finite bijection needed before applying `completionIn_map` and
only then transporting by `posEmbedding`.
-/

namespace PackedPermPuncturedEquiv

open Finset
open scoped Classical
open HindmanStarPairTransport
open SplitCertificateNatTransport

/-- Finite position of a punctured vertex after removing the vertex mapped to `12`. -/
def puncturedToFin12 (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12)
    (v : {v : Fin 13 // v ≠ v0}) : Fin 12 :=
  ⟨(σ v.val).val, by
    have hne12 : σ v.val ≠ 12 := by
      intro h
      exact v.property (σ.injective (h.trans hnew.symm))
    have hlt : (σ v.val).val < 13 := (σ v.val).isLt
    have hneval : (σ v.val).val ≠ 12 := by
      intro hv
      exact hne12 (Fin.ext hv)
    omega⟩

theorem puncturedToFin12_injective
    (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12) :
    Function.Injective (puncturedToFin12 σ v0 hnew) := by
  intro a b h
  apply Subtype.ext
  apply σ.injective
  apply Fin.ext
  have hv := congrArg Fin.val h
  exact hv

/-- Inverse finite coordinate map, choosing the preimage under `σ`. -/
def fin12ToPunctured (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12)
    (i : Fin 12) : {v : Fin 13 // v ≠ v0} :=
  ⟨σ.symm ⟨i.val, by have hi : i.val < 12 := i.isLt; omega⟩, by
    intro hv
    have hs := congrArg σ hv
    rw [σ.apply_symm_apply, hnew] at hs
    have hv12 : i.val = 12 := congrArg Fin.val hs
    have hi : i.val < 12 := i.isLt
    omega⟩

/-- Finite equivalence between the punctured thirteen-point support and `Fin 12`. -/
def puncturedEquiv
    (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12) :
    {v : Fin 13 // v ≠ v0} ≃ Fin 12 where
  toFun := puncturedToFin12 σ v0 hnew
  invFun := fin12ToPunctured σ v0 hnew
  left_inv := by
    intro v
    apply Subtype.ext
    change σ.symm ⟨(σ v.val).val, _⟩ = v.val
    have hfin : (⟨(σ v.val).val, _⟩ : Fin 13) = σ v.val := Fin.ext rfl
    rw [hfin]
    exact σ.symm_apply_apply v.val
  right_inv := by
    intro i
    apply Fin.ext
    change (σ (σ.symm ⟨i.val, _⟩)).val = i.val
    rw [σ.apply_symm_apply]

theorem puncturedEquiv_apply_val
    (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12)
    (v : {v : Fin 13 // v ≠ v0}) :
    ((puncturedEquiv σ v0 hnew v).val : ℕ) = (σ v.val).val := by
  rfl

/-- The positive-natural permutation embedding agrees with `posEmbedding` after puncturing. -/
theorem embeddingOfEquiv_eq_posEmbedding_punctured
    (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12)
    (v : Fin 13) (hv : v ≠ v0) :
    embeddingOfEquiv σ v =
      posEmbedding (puncturedEquiv σ v0 hnew ⟨v,hv⟩) := by
  rfl

#print axioms puncturedEquiv
#print axioms embeddingOfEquiv_eq_posEmbedding_punctured

end PackedPermPuncturedEquiv
