import HindmanStarPairTransport
import SplitCertificateNatTransport
import CompletionMapCommute
import SplitCertificateCompletionRepresentation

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
open LinearSpacePuncturedCompletion
open E19AtomicMask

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


/-- Inclusion of the punctured vertex subtype into `Fin 13`. -/
def puncturedValEmbedding (v0 : Fin 13) : {v : Fin 13 // v ≠ v0} ↪ Fin 13 where
  toFun v := v.val
  inj' := by
    intro a b h
    exact Subtype.ext h

/-- A finset viewed in the punctured vertex subtype. -/
def punctureFinset (v0 : Fin 13) (A : Finset (Fin 13)) : Finset {v : Fin 13 // v ≠ v0} :=
  Finset.univ.filter fun x => x.val ∈ A

theorem map_punctureFinset_eq_of_not_mem
    (v0 : Fin 13) {A : Finset (Fin 13)} (hA : v0 ∉ A) :
    (punctureFinset v0 A).map (puncturedValEmbedding v0) = A := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨y,hy,rfl⟩
    exact (Finset.mem_filter.mp hy).2
  · intro hx
    have hxv0 : x ≠ v0 := by
      intro h
      subst x
      exact hA hx
    apply Finset.mem_map.mpr
    exact ⟨⟨x,hxv0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

theorem map_univ_puncturedValEmbedding (v0 : Fin 13) :
    Finset.univ.map (puncturedValEmbedding v0) = Finset.univ.erase v0 := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨y,_,rfl⟩
    exact Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩
  · intro hx
    have hxv0 : x ≠ v0 := (Finset.mem_erase.mp hx).1
    apply Finset.mem_map.mpr
    exact ⟨⟨x,hxv0⟩, Finset.mem_univ _, rfl⟩

#print axioms map_punctureFinset_eq_of_not_mem
#print axioms map_univ_puncturedValEmbedding


theorem image_filter_not13_eq_image_filter_not_v0
    (L : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13)
    (hnew : σ v0 = 12) :
    (L.image (Finset.map (embeddingOfEquiv σ))).filter (fun A => 13 ∉ A) =
      (L.filter (fun A => v0 ∉ A)).image (Finset.map (embeddingOfEquiv σ)) := by
  classical
  let e := embeddingOfEquiv σ
  have he13 : e v0 = 13 := by
    change (σ v0).val + 1 = 13
    have hv0val : (σ v0).val = 12 := congrArg Fin.val hnew
    omega
  ext Q
  constructor
  · intro hQ
    have hQimg : Q ∈ L.image (Finset.map e) := (Finset.mem_filter.mp hQ).1
    have hQ13 : 13 ∉ Q := (Finset.mem_filter.mp hQ).2
    rcases Finset.mem_image.mp hQimg with ⟨A,hA,rfl⟩
    have hv0A : v0 ∉ A := by
      intro hv0
      have : e v0 ∈ A.map e := Finset.mem_map.mpr ⟨v0,hv0,rfl⟩
      rw [he13] at this
      exact hQ13 this
    apply Finset.mem_image.mpr
    exact ⟨A, Finset.mem_filter.mpr ⟨hA,hv0A⟩, rfl⟩
  · intro hQ
    rcases Finset.mem_image.mp hQ with ⟨A,hA,rfl⟩
    have hAL : A ∈ L := (Finset.mem_filter.mp hA).1
    have hv0A : v0 ∉ A := (Finset.mem_filter.mp hA).2
    apply Finset.mem_filter.mpr
    constructor
    · exact Finset.mem_image.mpr ⟨A,hAL,rfl⟩
    · intro h13
      rcases Finset.mem_map.mp h13 with ⟨v,hv,hve⟩
      have hvv0 : v = v0 := e.injective (by rw [hve,he13])
      exact hv0A (hvv0 ▸ hv)

#print axioms image_filter_not13_eq_image_filter_not_v0


theorem image_puncturedLarge_map_valEmbedding
    (L : Finset (Finset (Fin 13))) (v0 : Fin 13)
    (hlargeavoid : ∀ A ∈ L, 3 ≤ A.card → v0 ∉ A) :
    (((L.filter fun A => 3 ≤ A.card).image (punctureFinset v0)).image
      (Finset.map (puncturedValEmbedding v0))) =
      L.filter (fun A => 3 ≤ A.card) := by
  classical
  let large := L.filter fun A => 3 ≤ A.card
  ext B
  constructor
  · intro hB
    rcases Finset.mem_image.mp hB with ⟨C,hC,rfl⟩
    rcases Finset.mem_image.mp hC with ⟨A,hA,rfl⟩
    have hAL : A ∈ L := (Finset.mem_filter.mp hA).1
    have hA3 : 3 ≤ A.card := (Finset.mem_filter.mp hA).2
    rw [map_punctureFinset_eq_of_not_mem v0 (hlargeavoid A hAL hA3)]
    exact hA
  · intro hB
    have hBL : B ∈ L := (Finset.mem_filter.mp hB).1
    have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
    apply Finset.mem_image.mpr
    refine ⟨punctureFinset v0 B, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨B,hB,rfl⟩
    · exact map_punctureFinset_eq_of_not_mem v0 (hlargeavoid B hBL hB3)

#print axioms image_puncturedLarge_map_valEmbedding


/-- Punctured completion in the ambient `Fin 13` vertex set is the inclusion-image of the
completion inside the punctured subtype. -/
theorem punctured_completion_map_valEmbedding
    (L : Finset (Finset (Fin 13))) (v0 : Fin 13)
    (hlargeavoid : ∀ A ∈ L, 3 ≤ A.card → v0 ∉ A) :
    completionIn (Finset.univ.erase v0) (L.filter fun A => 3 ≤ A.card) =
      (completionIn Finset.univ
        ((L.filter fun A => 3 ≤ A.card).image (punctureFinset v0))).image
        (Finset.map (puncturedValEmbedding v0)) := by
  classical
  let large := L.filter fun A => 3 ≤ A.card
  have hcomm := CompletionMapCommute.completionIn_map
    (puncturedValEmbedding v0) Finset.univ (large.image (punctureFinset v0))
  rw [map_univ_puncturedValEmbedding,
    image_puncturedLarge_map_valEmbedding L v0 hlargeavoid] at hcomm
  exact hcomm

#print axioms punctured_completion_map_valEmbedding


/-- Pointwise block transport: puncture, pass through the finite `Fin 12` equivalence, then
embed positively, is exactly the original block embedded by `embeddingOfEquiv`. -/
theorem map_puncture_puncturedEquiv_posEmbedding
    (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12)
    {A : Finset (Fin 13)} (hA : v0 ∉ A) :
    ((punctureFinset v0 A).map (puncturedEquiv σ v0 hnew).toEmbedding).map posEmbedding =
      A.map (embeddingOfEquiv σ) := by
  classical
  ext x
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨i,hi,rfl⟩
    rcases Finset.mem_map.mp hi with ⟨v,hv,rfl⟩
    have hvA : v.val ∈ A := (Finset.mem_filter.mp hv).2
    exact Finset.mem_map.mpr ⟨v.val,hvA,
      (embeddingOfEquiv_eq_posEmbedding_punctured σ v0 hnew v.val v.property).symm⟩
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨v,hv,rfl⟩
    have hvv0 : v ≠ v0 := by
      intro h
      subst v
      exact hA hv
    apply Finset.mem_map.mpr
    refine ⟨puncturedEquiv σ v0 hnew ⟨v,hvv0⟩, ?_, ?_⟩
    · apply Finset.mem_map.mpr
      exact ⟨⟨v,hvv0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    · exact (embeddingOfEquiv_eq_posEmbedding_punctured σ v0 hnew v hvv0).symm

#print axioms map_puncture_puncturedEquiv_posEmbedding


theorem puncturedVal_trans_embeddingOfEquiv
    (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12) :
    (puncturedValEmbedding v0).trans (embeddingOfEquiv σ) =
      (puncturedEquiv σ v0 hnew).toEmbedding.trans posEmbedding := by
  ext x
  exact embeddingOfEquiv_eq_posEmbedding_punctured σ v0 hnew x.val x.property

theorem map_valEmbedding_then_embeddingOfEquiv
    (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12)
    (A : Finset {v : Fin 13 // v ≠ v0}) :
    (A.map (puncturedValEmbedding v0)).map (embeddingOfEquiv σ) =
      (A.map (puncturedEquiv σ v0 hnew).toEmbedding).map posEmbedding := by
  rw [Finset.map_map, Finset.map_map, puncturedVal_trans_embeddingOfEquiv]

#print axioms map_valEmbedding_then_embeddingOfEquiv


theorem image_valEmbedding_then_embeddingOfEquiv_family
    (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13) (hnew : σ v0 = 12)
    (F : Finset (Finset {v : Fin 13 // v ≠ v0})) :
    (F.image (Finset.map (puncturedValEmbedding v0))).image (Finset.map (embeddingOfEquiv σ)) =
      (F.image (Finset.map (puncturedEquiv σ v0 hnew).toEmbedding)).image
        (Finset.map posEmbedding) := by
  classical
  rw [Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro A hA
  exact map_valEmbedding_then_embeddingOfEquiv σ v0 hnew A

/-- Transport of the punctured residual family all the way to the positive-natural image of
the corresponding `Fin 12` completion. -/
theorem residual_image_eq_fin12Completion_image
    (L : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13)
    (hnew : σ v0 = 12)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hlargeavoid : ∀ a ∈ L, 3 ≤ a.card → v0 ∉ a) :
    (L.image (Finset.map (embeddingOfEquiv σ))).filter (fun A => 13 ∉ A) =
      ((completionIn Finset.univ
        ((L.filter fun A => 3 ≤ A.card).image (punctureFinset v0))).image
        (Finset.map (puncturedEquiv σ v0 hnew).toEmbedding)).image
        (Finset.map posEmbedding) := by
  classical
  let largeSub := (L.filter fun A => 3 ≤ A.card).image (punctureFinset v0)
  calc
    (L.image (Finset.map (embeddingOfEquiv σ))).filter (fun A => 13 ∉ A)
        = (L.filter (fun A => v0 ∉ A)).image (Finset.map (embeddingOfEquiv σ)) :=
          image_filter_not13_eq_image_filter_not_v0 L σ v0 hnew
    _ = (completionIn (Finset.univ.erase v0)
          (L.filter fun A => 3 ≤ A.card)).image (Finset.map (embeddingOfEquiv σ)) := by
          rw [LinearSpacePuncturedCompletion.residual_eq_completionIn_erase
            L v0 hsize hlin hcov hlargeavoid]
    _ = ((completionIn Finset.univ largeSub).image
          (Finset.map (puncturedValEmbedding v0))).image (Finset.map (embeddingOfEquiv σ)) := by
          rw [punctured_completion_map_valEmbedding L v0 hlargeavoid]
    _ = ((completionIn Finset.univ largeSub).image
          (Finset.map (puncturedEquiv σ v0 hnew).toEmbedding)).image
          (Finset.map posEmbedding) := by
          exact image_valEmbedding_then_embeddingOfEquiv_family σ v0 hnew
            (completionIn Finset.univ largeSub)

#print axioms residual_image_eq_fin12Completion_image


/-- Final residual equality, modulo the row-level large-block image identity. -/
theorem residual_image_eq_natCompletionFamily_of_largeImage
    (L : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13)
    (hnew : σ v0 = 12)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hlargeavoid : ∀ a ∈ L, 3 ≤ a.card → v0 ∉ a)
    (blocks : List Nat)
    (hb : blocks.all (· < 2 ^ 12) = true)
    (hlarge12 :
      (((L.filter fun A => 3 ≤ A.card).image (punctureFinset v0)).image
        (Finset.map (puncturedEquiv σ v0 hnew).toEmbedding)) =
        blocks.toFinset.image (decode 12)) :
    (L.image (Finset.map (embeddingOfEquiv σ))).filter (fun A => 13 ∉ A) =
      natCompletionFamily blocks := by
  classical
  let largeSub := (L.filter fun A => 3 ≤ A.card).image (punctureFinset v0)
  have hlarge12' : largeSub.image (Finset.map (puncturedEquiv σ v0 hnew).toEmbedding) =
      blocks.toFinset.image (decode 12) := hlarge12
  have hcomm := CompletionMapCommute.completionIn_map
    (puncturedEquiv σ v0 hnew).toEmbedding Finset.univ largeSub
  rw [Finset.map_univ_equiv] at hcomm
  rw [hlarge12'] at hcomm
  rw [residual_image_eq_fin12Completion_image L σ v0 hnew hsize hlin hcov hlargeavoid]
  change (((completionIn Finset.univ largeSub).image
    (Finset.map (puncturedEquiv σ v0 hnew).toEmbedding)).image (Finset.map posEmbedding)) =
    natCompletionFamily blocks
  rw [← hcomm]
  exact (SplitCertificateCompletionRepresentation.natCompletionFamily_eq_image_completionIn blocks hb).symm

#print axioms residual_image_eq_natCompletionFamily_of_largeImage


/-- Endpoint-shaped consequence: once the row-level large-block image identity is supplied,
the kernel-checked split certificate yields the subtype proper coloring of the original
`Fin 13` family. -/
theorem exists_fin13SubtypeColoring_of_certificate_of_largeImage
    (L : Finset (Finset (Fin 13))) (σ : Fin 13 ≃ Fin 13) (v0 : Fin 13)
    (hnew : σ v0 = 12)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ x y : Fin 13, x ≠ y → ∃ e ∈ L, x ∈ e ∧ y ∈ e)
    (hlargeavoid : ∀ a ∈ L, 3 ≤ a.card → v0 ∉ a)
    (blocks colors : List Nat)
    (hb : blocks.all (· < 2 ^ 12) = true)
    (hcert : SplitCert.splitCertificateOK 12 12 blocks colors = true)
    (hlarge12 :
      (((L.filter fun A => 3 ≤ A.card).image (punctureFinset v0)).image
        (Finset.map (puncturedEquiv σ v0 hnew).toEmbedding)) =
        blocks.toFinset.image (decode 12)) :
    ∃ d : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  have hres := residual_image_eq_natCompletionFamily_of_largeImage
    L σ v0 hnew hsize hlin hcov hlargeavoid blocks hb hlarge12
  exact exists_fin13SubtypeColoring_of_certificate_of_missing_large_vertex
    L σ v0 hsize hlargeavoid hnew blocks colors hcert hres

#print axioms exists_fin13SubtypeColoring_of_certificate_of_largeImage

end PackedPermPuncturedEquiv
