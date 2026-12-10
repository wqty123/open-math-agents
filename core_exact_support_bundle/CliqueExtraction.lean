import Mathlib

/-!
Enumeration interface for a six-clique of large blocks.

The finite high-clique leaf starts with an unordered finset `C` of six blocks.  The PBD
certificate is indexed by `Fin 6`; this file constructs that indexing and transfers the
linear/pairwise-intersection hypotheses without any unverified enumeration.
-/

namespace E19CliqueExtraction

open scoped Classical

noncomputable def enumSix (C : Finset (Finset (Fin 13))) (h : C.card = 6) :
    Fin 6 → Finset (Fin 13) :=
  fun i => ((Fintype.equivFinOfCardEq (α := C) (n := 6) (by simp [Fintype.card_coe, h])).symm i).1

theorem enumSix_mem (C : Finset (Finset (Fin 13))) (h : C.card = 6) (i : Fin 6) :
    enumSix C h i ∈ C := by
  unfold enumSix
  exact (((Fintype.equivFinOfCardEq (α := C) (n := 6) (by simp [Fintype.card_coe, h])).symm i)).2

theorem enumSix_injective (C : Finset (Finset (Fin 13))) (h : C.card = 6) :
    Function.Injective (enumSix C h) := by
  intro i j hij
  unfold enumSix at hij
  let e : C ≃ Fin 6 :=
    Fintype.equivFinOfCardEq (α := C) (n := 6) (by simp [Fintype.card_coe, h])
  have hsub : e.symm i = e.symm j := Subtype.ext hij
  exact e.symm.injective hsub

theorem enumSix_surjective (C : Finset (Finset (Fin 13))) (h : C.card = 6) :
    ∀ B ∈ C, ∃ i : Fin 6, enumSix C h i = B := by
  intro B hB
  let e : C ≃ Fin 6 :=
    Fintype.equivFinOfCardEq (α := C) (n := 6) (by simp [Fintype.card_coe, h])
  let x : C := ⟨B, hB⟩
  refine ⟨e x, ?_⟩
  unfold enumSix
  change (e.symm (e x)).1 = B
  simp [x]

theorem enumSix_pairwise_nonempty
    (C : Finset (Finset (Fin 13))) (h : C.card = 6)
    (hpairC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty) :
    ∀ i j : Fin 6, i ≠ j → ((enumSix C h i) ∩ (enumSix C h j)).Nonempty := by
  intro i j hij
  have hne : enumSix C h i ≠ enumSix C h j := by
    intro heq
    exact hij (enumSix_injective C h heq)
  exact hpairC _ (enumSix_mem C h i) _ (enumSix_mem C h j) hne

theorem enumSix_linear
    (C : Finset (Finset (Fin 13))) (h : C.card = 6)
    (hlinC : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1) :
    ∀ i j : Fin 6, i ≠ j → ((enumSix C h i) ∩ (enumSix C h j)).card ≤ 1 := by
  intro i j hij
  have hne : enumSix C h i ≠ enumSix C h j := by
    intro heq
    exact hij (enumSix_injective C h heq)
  exact hlinC _ (enumSix_mem C h i) _ (enumSix_mem C h j) hne


theorem image_enumSix_univ (C : Finset (Finset (Fin 13))) (h : C.card = 6) :
    (Finset.univ.image (enumSix C h)) = C := by
  ext B
  constructor
  · intro hB
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hB
    rw [← hi]
    exact enumSix_mem C h i
  · intro hB
    obtain ⟨i, hi⟩ := enumSix_surjective C h B hB
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩

theorem sum_enumSix_eq_sum (C : Finset (Finset (Fin 13))) (h : C.card = 6)
    (f : Finset (Fin 13) → ℕ) :
    ∑ i : Fin 6, f (enumSix C h i) = ∑ a ∈ C, f a := by
  have hright : ∑ a ∈ C, f a = ∑ x ∈ Finset.univ.image (enumSix C h), f x := by
    rw [image_enumSix_univ C h]
  rw [hright]
  symm
  apply Finset.sum_image
  intro i hi j hj hij
  exact enumSix_injective C h hij


theorem biUnion_enumSix_univ_eq (C : Finset (Finset (Fin 13))) (h : C.card = 6) :
    (Finset.univ.biUnion fun i => enumSix C h i) = C.biUnion id := by
  ext z
  constructor
  · intro hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨i, -, hiB⟩ := hz
    rw [Finset.mem_biUnion]
    exact ⟨enumSix C h i, enumSix_mem C h i, hiB⟩
  · intro hz
    rw [Finset.mem_biUnion] at hz
    obtain ⟨B, hB, hzB⟩ := hz
    obtain ⟨i, hi⟩ := enumSix_surjective C h B hB
    rw [Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ i, by rwa [hi]⟩

#print axioms E19CliqueExtraction.biUnion_enumSix_univ_eq

#print axioms E19CliqueExtraction.image_enumSix_univ
#print axioms E19CliqueExtraction.sum_enumSix_eq_sum

#print axioms E19CliqueExtraction.enumSix_surjective
#print axioms E19CliqueExtraction.enumSix_pairwise_nonempty
#print axioms E19CliqueExtraction.enumSix_linear

end E19CliqueExtraction
