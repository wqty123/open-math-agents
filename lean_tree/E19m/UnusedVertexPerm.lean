import Mathlib

/-!
Constrained permutation of the new vertices of two candidate blocks.

This is the unused-vertex symmetry behind the quotiented anchored certificate: two candidate
blocks with the same used intersection and equally many unused vertices differ by a permutation
fixing every used vertex.
-/

namespace E19UnusedVertex

open scoped Classical

/-- Embedding of the subtype of `D` into the subtype of a containing finset `U`. -/
def liftEmbedding {α : Type*} [DecidableEq α] (D U : Finset α) (h : D ⊆ U) :
    {x // x ∈ D} ↪ {x // x ∈ U} where
  toFun x := ⟨x.1, h x.2⟩
  inj' a b hab := Subtype.ext (congrArg (fun z : {x // x ∈ U} => z.1) hab)

/-- View a finset `D` as a finset of the subtype of a containing finset `U`. -/
def liftTo {α : Type*} [DecidableEq α] (D U : Finset α) (h : D ⊆ U) :
    Finset {x // x ∈ U} :=
  D.attach.map (liftEmbedding D U h)

theorem mem_liftTo {α : Type*} [DecidableEq α] {D U : Finset α} (h : D ⊆ U)
    {x : {x // x ∈ U}} :
    x ∈ liftTo D U h ↔ x.1 ∈ D := by
  constructor
  · intro hx
    unfold liftTo at hx
    rw [Finset.mem_map] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have : x.1 = y.1 := (congrArg Subtype.val hxy).symm
    rw [this]
    exact y.2
  · intro hx
    unfold liftTo
    rw [Finset.mem_map]
    refine ⟨⟨x.1, hx⟩, Finset.mem_attach _ _, ?_⟩
    exact Subtype.ext rfl

@[simp]
theorem card_liftTo {α : Type*} [DecidableEq α] (D U : Finset α) (h : D ⊆ U) :
    (liftTo D U h).card = D.card := by
  simp [liftTo, liftEmbedding]

/-- Two equal-cardinality finsets differ by a permutation which fixes every element outside
their union.  No disjointness assumption is needed. -/
theorem exists_perm_map_eq_fixing_outside_union {α : Type*} [DecidableEq α]
    (D1 D2 : Finset α) (hcard : D1.card = D2.card) :
    ∃ σ : Equiv.Perm α,
      (∀ x, x ∉ D1 ∪ D2 → σ x = x) ∧
      D1.map σ.toEmbedding = D2 := by
  classical
  let U : Finset α := D1 ∪ D2
  have h1sub : D1 ⊆ U := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  have h2sub : D2 ⊆ U := by
    intro x hx
    exact Finset.mem_union.mpr (Or.inr hx)
  let L1 : Finset {x // x ∈ U} := liftTo D1 U h1sub
  let L2 : Finset {x // x ∈ U} := liftTo D2 U h2sub
  have hcardL : L1.card = L2.card := by
    simp [L1, L2, hcard]
  obtain ⟨σu, hσu⟩ := Equiv.Perm.exists_map_finset_eq L1 L2 hcardL
  let σ : Equiv.Perm α := Equiv.Perm.subtypeCongr σu (Equiv.refl _)
  refine ⟨σ, ?_, ?_⟩
  · intro x hx
    have hxU : x ∉ U := by
      simpa [U] using hx
    have hnot : ¬ x ∈ U := hxU
    rw [Equiv.Perm.subtypeCongr.right_apply σu (Equiv.refl _) hnot]
    rfl
  · apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rw [Finset.mem_map] at hy
      obtain ⟨x, hxD1, rfl⟩ := hy
      have hxU : x ∈ U := h1sub hxD1
      have hxL1 : ⟨x, hxU⟩ ∈ L1 := by
        rw [mem_liftTo]
        exact hxD1
      have hxmap : σu ⟨x, hxU⟩ ∈ L1.map σu.toEmbedding := by
        rw [Finset.mem_map]
        exact ⟨⟨x, hxU⟩, hxL1, rfl⟩
      have hxL2 : σu ⟨x, hxU⟩ ∈ L2 := by
        rwa [hσu] at hxmap
      have hvalD2 : (σu ⟨x, hxU⟩).1 ∈ D2 := by
        rw [← mem_liftTo h2sub]
        exact hxL2
      have happly : σ x = (σu ⟨x, hxU⟩).1 := by
        exact Equiv.Perm.subtypeCongr.left_apply σu (Equiv.refl _) hxU
      show σ x ∈ D2
      rw [happly]
      exact hvalD2
    · rw [Finset.card_map]
      omega

#print axioms E19UnusedVertex.exists_perm_map_eq_fixing_outside_union


/-- The exact unused-vertex symmetry used by quotiented saturation certificates.  If two
candidate blocks have the same intersection with the used support and the same number of new
vertices, they differ by a permutation fixing the support pointwise. -/
theorem exists_perm_fixing_support_map_block {α : Type*} [DecidableEq α]
    (S B1 B2 : Finset α)
    (hinter : B1 ∩ S = B2 ∩ S)
    (hcard : (B1 \ S).card = (B2 \ S).card) :
    ∃ σ : Equiv.Perm α,
      (∀ x ∈ S, σ x = x) ∧
      B1.map σ.toEmbedding = B2 := by
  classical
  let D1 := B1 \ S
  let D2 := B2 \ S
  have hDcard : D1.card = D2.card := hcard
  obtain ⟨σ, hfixOut, hmapD⟩ := exists_perm_map_eq_fixing_outside_union D1 D2 hDcard
  have hfixS : ∀ x ∈ S, σ x = x := by
    intro x hxS
    have hxD1 : x ∉ D1 := by
      intro hx
      exact (Finset.mem_sdiff.mp hx).2 hxS
    have hxD2 : x ∉ D2 := by
      intro hx
      exact (Finset.mem_sdiff.mp hx).2 hxS
    have hxnotunion : x ∉ D1 ∪ D2 := by
      intro hxu
      rcases Finset.mem_union.mp hxu with hx | hx
      · exact hxD1 hx
      · exact hxD2 hx
    exact hfixOut x hxnotunion
  refine ⟨σ, hfixS, ?_⟩
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    rw [Finset.mem_map] at hy
    obtain ⟨x, hxB1, rfl⟩ := hy
    by_cases hxS : x ∈ S
    · have hxI1 : x ∈ B1 ∩ S := Finset.mem_inter.mpr ⟨hxB1, hxS⟩
      have hxI2 : x ∈ B2 ∩ S := by
        rwa [← hinter]
      show σ x ∈ B2
      rw [hfixS x hxS]
      exact (Finset.mem_inter.mp hxI2).1
    · have hxD1 : x ∈ D1 := Finset.mem_sdiff.mpr ⟨hxB1, hxS⟩
      have hxmapD1 : σ x ∈ D1.map σ.toEmbedding := by
        rw [Finset.mem_map]
        exact ⟨x, hxD1, rfl⟩
      have hxD2 : σ x ∈ D2 := by
        rwa [hmapD] at hxmapD1
      exact (Finset.mem_sdiff.mp hxD2).1
  · have hc1 := Finset.card_inter_add_card_sdiff B1 S
    have hc2 := Finset.card_inter_add_card_sdiff B2 S
    have hcard12 : B1.card = B2.card := by
      rw [← hc1, ← hc2, hinter, hcard]
    rw [Finset.card_map]
    exact le_of_eq hcard12.symm

#print axioms E19UnusedVertex.exists_perm_fixing_support_map_block


theorem block_map_eq_self_of_fixed {α : Type*} [DecidableEq α]
    (S B : Finset α) (hsub : ∀ x ∈ B, x ∈ S)
    (σ : Equiv.Perm α) (hfix : ∀ x ∈ S, σ x = x) :
    B.map σ.toEmbedding = B := by
  classical
  ext x
  constructor
  · intro hx
    rw [Finset.mem_map] at hx
    obtain ⟨y, hyB, hxy⟩ := hx
    have hyS : y ∈ S := hsub y hyB
    have hyfix : σ y = y := hfix y hyS
    change σ y = x at hxy
    rw [hyfix] at hxy
    rw [← hxy]
    exact hyB
  · intro hx
    rw [Finset.mem_map]
    refine ⟨x, hx, ?_⟩
    exact hfix x (hsub x hx)

/-- If a permutation fixes the support pointwise, it fixes the whole block family under the
usual blockwise image action. -/
theorem image_family_eq_self_of_support_fixed {α : Type*} [DecidableEq α]
    (W : Finset (Finset α)) (S : Finset α)
    (hsupport : ∀ B ∈ W, ∀ x ∈ B, x ∈ S)
    (σ : Equiv.Perm α) (hfix : ∀ x ∈ S, σ x = x) :
    W.image (fun B => B.map σ.toEmbedding) = W := by
  classical
  conv_rhs => rw [← Finset.image_id (s := W)]
  apply Finset.image_congr
  intro B hB
  exact block_map_eq_self_of_fixed S B (hsupport B hB) σ hfix

#print axioms E19UnusedVertex.image_family_eq_self_of_support_fixed


/-- Blockwise image action used in anchored saturation certificates. -/
def imgFam {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  W.image fun B => B.map e.toEmbedding

theorem imgFam_trans {n : ℕ} (e f : Fin n ≃ Fin n)
    (W : Finset (Finset (Fin n))) :
    imgFam (e.trans f) W = imgFam f (imgFam e W) := by
  ext B
  simp [imgFam, Finset.map_map, Equiv.trans_toEmbedding]

theorem imgFam_insert {n : ℕ} (e : Fin n ≃ Fin n)
    (W : Finset (Finset (Fin n))) (B : Finset (Fin n)) :
    imgFam e (insert B W) = insert (B.map e.toEmbedding) (imgFam e W) := by
  ext A
  simp [imgFam]

theorem imgFam_id {n : ℕ} (W : Finset (Finset (Fin n))) :
    imgFam (Equiv.refl (Fin n)) W = W := by
  ext B
  simp [imgFam]

theorem symm_fixed_of_fixed {α : Type*} [DecidableEq α]
    (S : Finset α) (σ : Equiv.Perm α) (hfix : ∀ x ∈ S, σ x = x) :
    ∀ x ∈ S, σ.symm x = x := by
  intro x hx
  apply σ.injective
  rw [σ.apply_symm_apply]
  exact (hfix x hx).symm

theorem map_symm_eq_of_map_eq {α : Type*} [DecidableEq α]
    (B1 B2 : Finset α) (σ : Equiv.Perm α)
    (h : B1.map σ.toEmbedding = B2) :
    B2.map σ.symm.toEmbedding = B1 := by
  have hcongr := congrArg (fun X : Finset α => X.map σ.symm.toEmbedding) h
  simp only [Finset.map_map] at hcongr
  have hemb : σ.toEmbedding.trans σ.symm.toEmbedding = Function.Embedding.refl α := by
    ext x
    simp
  rw [hemb] at hcongr
  simpa using hcongr.symm

/-- Quotient transfer for saturation witnesses.  If `σ` fixes the current family and sends
representative candidate `B1` to another candidate `B2`, then any relabelling witness for the
extension by `B1` also yields one for the extension by `B2`, by first undoing `σ`. -/
theorem imgFam_extension_transfer {n : ℕ}
    (W : Finset (Finset (Fin n))) (B1 B2 : Finset (Fin n))
    (σ e : Fin n ≃ Fin n)
    (hfamily : imgFam σ W = W)
    (hmap : B1.map σ.toEmbedding = B2) :
    imgFam (σ.symm.trans e) (insert B2 W) = imgFam e (insert B1 W) := by
  have hfamily_symm : imgFam σ.symm W = W := by
    have hcomp : imgFam σ.symm (imgFam σ W) = W := by
      rw [← imgFam_trans]
      have htrans : σ.trans σ.symm = Equiv.refl (Fin n) := by
        ext x
        simp
      rw [htrans]
      exact imgFam_id W
    rw [hfamily] at hcomp
    exact hcomp
  have hmap_symm : B2.map σ.symm.toEmbedding = B1 :=
    map_symm_eq_of_map_eq B1 B2 σ hmap
  rw [imgFam_trans]
  rw [imgFam_insert, hmap_symm, hfamily_symm]

#print axioms E19UnusedVertex.imgFam_extension_transfer


/-- Intersections with a pointwise-fixed block are preserved exactly by the permutation. -/
theorem map_inter_fixed_block {α : Type*} [DecidableEq α]
    (U B : Finset α) (σ : Equiv.Perm α)
    (hfixU : ∀ x ∈ U, σ x = x) :
    (B.map σ.toEmbedding) ∩ U = (B ∩ U).map σ.toEmbedding := by
  classical
  rw [Finset.map_inter]
  have hU : U.map σ.toEmbedding = U := by
    ext x
    constructor
    · intro hx
      rw [Finset.mem_map] at hx
      obtain ⟨y, hyU, hxy⟩ := hx
      change σ y = x at hxy
      rw [hfixU y hyU] at hxy
      rw [← hxy]
      exact hyU
    · intro hx
      rw [Finset.mem_map]
      exact ⟨x, hx, hfixU x hx⟩
  rw [hU]

theorem map_inter_fixed_block_card {α : Type*} [DecidableEq α]
    (U B : Finset α) (σ : Equiv.Perm α)
    (hfixU : ∀ x ∈ U, σ x = x) :
    ((B.map σ.toEmbedding) ∩ U).card = (B ∩ U).card := by
  rw [map_inter_fixed_block U B σ hfixU, Finset.card_map]

#print axioms E19UnusedVertex.map_inter_fixed_block_card

end E19UnusedVertex
