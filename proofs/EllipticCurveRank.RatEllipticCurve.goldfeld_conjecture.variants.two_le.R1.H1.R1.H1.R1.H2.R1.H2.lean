import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1
import Mathlib

open EllipticCurveRank

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_variants_two_le_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro P _ H
  let S : Finset ℕ := (Finset.Icc 1 H).filter fun a : ℕ ↦
    a % 4 = 0 ∧ Squarefree (a / 4) ∧ (a / 4) % 4 ≠ 1 ∧ P ((a / 4 : ℕ) : ℤ)
  let f : ℕ → ℤ := fun a ↦ ((a / 4 : ℕ) : ℤ)
  have hf : Set.InjOn f S := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2.1
    have hb' := (Finset.mem_filter.mp hb).2.1
    have hdiv : a / 4 = b / 4 := Int.ofNat.inj hab
    omega
  have hcard : S.card = ((S.image f : Finset ℤ) : Set ℤ).ncard := by
    rw [← Finset.card_image_of_injOn hf, Set.ncard_coe_finset]
  have hsub : (S.image f : Set ℤ) ⊆
      {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ P d} := by
    intro d hd
    rw [Finset.mem_coe, Finset.mem_image] at hd
    obtain ⟨a, ha, rfl⟩ := hd
    have ha_mem := Finset.mem_filter.mp ha
    have ha_icc := Finset.mem_Icc.mp ha_mem.1
    have ha_mod : a % 4 = 0 := ha_mem.2.1
    have ha_sq : Squarefree (a / 4) := ha_mem.2.2.1
    have ha_P : P ((a / 4 : ℕ) : ℤ) := ha_mem.2.2.2.2
    have hpos : 0 < a / 4 := by omega
    have hle : a / 4 ≤ H := by omega
    refine ⟨⟨?_, ?_⟩, ?_, ha_P⟩
    · exact Int.natCast_ne_zero.mpr (Nat.ne_of_gt hpos)
    · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr hle
    · exact Int.squarefree_natCast.mpr ha_sq
  have hfin : {d ∈ RatEllipticCurve.twistIndexLE H | Squarefree d ∧ P d}.Finite :=
    (Set.finite_Icc (-(H : ℤ)) H).subset (fun _ h ↦ abs_le.mp h.1.2)
  rw [hcard]
  exact Set.ncard_le_ncard hsub hfin
