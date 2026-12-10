import Mathlib

/-!
Permutation invariance of the exact-cover invariants used by representative-case reductions.

These lemmas are deliberately coordinate-free: they say that linearity, intersection,
cardinality cost, and support are unchanged when an entire family of vertex blocks is
transported by a permutation of the thirteen points.
-/

namespace E19PermutationInvariance

open Finset

def imgFamily {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  W.image fun A => A.map e.toEmbedding

def supportFamily {n : ℕ} (W : Finset (Finset (Fin n))) : Finset (Fin n) :=
  W.biUnion id

theorem imgFamily_injective {n : ℕ} (e : Fin n ≃ Fin n) :
    Function.Injective fun A : Finset (Fin n) => A.map e.toEmbedding :=
  Finset.map_injective e.toEmbedding

theorem card_imgFamily {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n))) :
    (imgFamily e W).card = W.card := by
  rw [imgFamily, Finset.card_image_of_injective]
  exact imgFamily_injective e

theorem inter_img_eq_img_inter {n : ℕ} (e : Fin n ≃ Fin n)
    (A B : Finset (Fin n)) :
    (A.map e.toEmbedding) ∩ (B.map e.toEmbedding) = (A ∩ B).map e.toEmbedding := by
  rw [Finset.map_inter]

theorem linear_imgFamily {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n)))
    (hlin : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).card ≤ 1) :
    ∀ A' ∈ imgFamily e W, ∀ B' ∈ imgFamily e W, A' ≠ B' → (A' ∩ B').card ≤ 1 := by
  intro A' hA' B' hB' hne'
  rw [imgFamily, Finset.mem_image] at hA' hB'
  obtain ⟨A, hA, rfl⟩ := hA'
  obtain ⟨B, hB, rfl⟩ := hB'
  have hne : A ≠ B := by
    intro hEq
    apply hne'
    rw [hEq]
  rw [inter_img_eq_img_inter, Finset.card_map]
  exact hlin A hA B hB hne

theorem nonempty_inter_img_iff {n : ℕ} (e : Fin n ≃ Fin n)
    {A B : Finset (Fin n)} :
    ((A.map e.toEmbedding) ∩ (B.map e.toEmbedding)).Nonempty ↔ (A ∩ B).Nonempty := by
  rw [inter_img_eq_img_inter]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h
    rw [Finset.mem_map] at hx
    obtain ⟨y, hy, -⟩ := hx
    exact ⟨y, hy⟩
  · intro h
    exact h.map

theorem pairwise_intersecting_imgFamily {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n)))
    (hpair : ∀ A ∈ W, ∀ B ∈ W, A ≠ B → (A ∩ B).Nonempty) :
    ∀ A' ∈ imgFamily e W, ∀ B' ∈ imgFamily e W, A' ≠ B' → (A' ∩ B').Nonempty := by
  intro A' hA' B' hB' hne'
  rw [imgFamily, Finset.mem_image] at hA' hB'
  obtain ⟨A, hA, rfl⟩ := hA'
  obtain ⟨B, hB, rfl⟩ := hB'
  have hne : A ≠ B := by
    intro hEq
    apply hne'
    rw [hEq]
  exact (nonempty_inter_img_iff e).mpr (hpair A hA B hB hne)

theorem sum_cost_imgFamily {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n)))
    (cost : ℕ → ℕ) :
    (∑ A ∈ imgFamily e W, cost A.card) = ∑ A ∈ W, cost A.card := by
  rw [imgFamily, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro A _
    rw [Finset.card_map]
  · intro A _ B _ hEq
    exact imgFamily_injective e hEq

theorem support_imgFamily {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n))) :
    supportFamily (imgFamily e W) = (supportFamily W).map e.toEmbedding := by
  ext x
  simp [supportFamily, imgFamily, Finset.mem_biUnion]

theorem support_imgFamily_card {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n))) :
    (supportFamily (imgFamily e W)).card = (supportFamily W).card := by
  rw [support_imgFamily, Finset.card_map]

theorem filter_card_imgFamily {n : ℕ} (e : Fin n ≃ Fin n) (W : Finset (Finset (Fin n))) (p : ℕ → Prop)
    [DecidablePred fun A : Finset (Fin n) => p A.card] :
    (imgFamily e W).filter (fun A => p A.card) =
      imgFamily e (W.filter fun A => p A.card) := by
  ext A
  simp [imgFamily]
  constructor
  · rintro ⟨⟨B, hB, rfl⟩, hp⟩
    exact ⟨B, ⟨hB, by rwa [Finset.card_map] at hp⟩, rfl⟩
  · rintro ⟨B, ⟨hB, hp⟩, rfl⟩
    exact ⟨⟨B, hB, rfl⟩, by rwa [Finset.card_map]⟩

#print axioms support_imgFamily_card
#print axioms linear_imgFamily
#print axioms sum_cost_imgFamily

end E19PermutationInvariance
