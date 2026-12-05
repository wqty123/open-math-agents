import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1
import Mathlib

/-! Proof of the arithmetic-progression-free unfolding step. -/

-- Credit: @wqty123

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_proof

private lemma apFree_fin_iff {S : Set ℕ} {k : ℕ} (hk : 1 < k) :
    S.IsAPOfLengthFree k ↔
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < (k : ℕ∞) → a + i * d ∈ S := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x
      simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ S := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (by exact_mod_cast Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0 (by omega)
      rw [hs] at hcard
      exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i (by exact_mod_cast hi))⟩).elim

private lemma apFree_top_iff {S : Set ℕ} :
    S.IsAPOfLengthFree ⊤ ↔
      ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < (⊤ : ℕ∞) → a + i * d ∈ S := by
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T : Set ℕ := Set.range f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : T = {a + n • d | (n : ℕ) (_ : n < (⊤ : ℕ∞))} := by
      ext x
      simp [T, f]
    have hinf : T.Infinite := Set.infinite_range_of_injective hf
    have : Infinite T := Set.infinite_coe_iff.mpr hinf
    have hcard : ENat.card T = ⊤ := ENat.card_eq_top_of_infinite
    have hsub : T ⊆ S := by
      rintro x ⟨i, rfl⟩
      exact hterms i (ENat.natCast_lt_top i)
    have hle : (⊤ : ℕ∞) ≤ 1 := hA T hsub ⟨a, d, hcard, hT⟩
    simp at hle
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) : a + i * d ∈ T := by
      rw [hterms]
      exact ⟨i, ENat.natCast_lt_top i, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]
          rintro _ ⟨i, -, rfl⟩
          simp
        · apply Set.singleton_subset_iff.mpr
          simpa using hmem 0
      rw [hs] at hcard
      simp at hcard
    exact (hno ⟨a, d, hd, fun i _ => hsub (hmem i)⟩).elim

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_proof

open OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1_proof

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R3_H2_R1.H1 := by
  intro S k
  by_cases htop : k = ⊤
  · subst k
    constructor
    · intro h
      right
      exact apFree_top_iff.mp h
    · intro h
      apply apFree_top_iff.mpr
      rcases h with hle | hno
      · simp at hle
      · exact hno
  · obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp htop
    by_cases hn : n ≤ 1
    · have hle : (n : ℕ∞) ≤ 1 := by exact_mod_cast hn
      constructor
      · exact fun _ => Or.inl hle
      · intro _ t _ _
        exact hle
    · have hnpos : 1 < n := by omega
      have hnle : ¬ (n : ℕ∞) ≤ 1 := by
        intro h
        exact hn (by exact_mod_cast h)
      constructor
      · intro h
        right
        exact (apFree_fin_iff hnpos).mp h
      · intro h
        apply (apFree_fin_iff hnpos).mpr
        rcases h with hbad | hno
        · exact (hnle hbad).elim
        · exact hno
