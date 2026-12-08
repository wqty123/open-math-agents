import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Local Euler-Factor Recurrence Bound

Proves `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3`:
for real `a, q` with `1 ≤ q` and `|a| ≤ q`, any sequence `x : ℕ → ℝ` satisfying
`x 0 = 1`, `x 1 = a`, and `x (k + 2) = a * x (k + 1) - q * x k` obeys
`|x k| ≤ (k + 1) * q ^ k` for all `k : ℕ`.

We factor `T^2 - a T + q = (T - α)(T - β)` in `ℂ`, verify `‖α‖ ≤ q` and `‖β‖ ≤ q` in both
the real (`a^2 ≥ 4 q`) and complex-conjugate (`a^2 < 4 q`) regimes, prove by strong induction
that `(x k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)`, and apply the triangle
inequality.
-/

namespace EulerRecurrenceBound

private lemma exists_roots_norm_le {a q : ℝ} (hq : 1 ≤ q) (ha : |a| ≤ q) :
    ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = (q : ℂ) ∧ ‖α‖ ≤ q ∧ ‖β‖ ≤ q := by
  set Δ : ℝ := a ^ 2 - 4 * q
  by_cases hΔ : 0 ≤ Δ
  · refine ⟨(((a + Real.sqrt Δ) / 2 : ℝ) : ℂ), (((a - Real.sqrt Δ) / 2 : ℝ) : ℂ), ?_, ?_, ?_, ?_⟩
    · norm_cast; ring
    · norm_cast
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ
      dsimp only [Δ] at hsq
      nlinarith
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hle : Real.sqrt Δ ≤ |a| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp only [Δ]; linarith)
      have h1 : |a + Real.sqrt Δ| ≤ |a| + Real.sqrt Δ := by
        calc |a + Real.sqrt Δ| ≤ |a| + |Real.sqrt Δ| := abs_add_le _ _
          _ = |a| + Real.sqrt Δ := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · rw [Complex.norm_real, Real.norm_eq_abs]
      have hle : Real.sqrt Δ ≤ |a| := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by dsimp only [Δ]; linarith)
      have h1 : |a - Real.sqrt Δ| ≤ |a| + Real.sqrt Δ := by
        calc |a - Real.sqrt Δ| ≤ |a| + |Real.sqrt Δ| := abs_sub _ _
          _ = |a| + Real.sqrt Δ := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
  · push Not at hΔ
    have hneg : 0 ≤ -Δ := by linarith
    have hsq : Real.sqrt (-Δ) ^ 2 = -Δ := Real.sq_sqrt hneg
    refine ⟨((a / 2 : ℝ) : ℂ) + ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ) * Complex.I,
            ((a / 2 : ℝ) : ℂ) - ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_, ?_, ?_⟩
    · push_cast; ring
    · have h1 : (((a / 2 : ℝ) : ℂ) + ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ) * Complex.I) *
          (((a / 2 : ℝ) : ℂ) - ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ) * Complex.I) =
          (((a / 2) ^ 2 + (Real.sqrt (-Δ) / 2) ^ 2 : ℝ) : ℂ) := by
        push_cast
        have hI : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination -(((Real.sqrt (-Δ) : ℂ) / 2) ^ 2) * hI
      rw [h1]
      congr 1
      dsimp only [Δ] at hsq
      nlinarith
    · have hnsq : ‖((a / 2 : ℝ) : ℂ) + ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = q := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
          Complex.mul_im, zero_add]
        dsimp only [Δ] at hsq
        nlinarith
      nlinarith [norm_nonneg (((a / 2 : ℝ) : ℂ) + ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ) * Complex.I)]
    · have hnsq : ‖((a / 2 : ℝ) : ℂ) - ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = q := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im, Complex.mul_im,
          add_zero, zero_sub]
        dsimp only [Δ] at hsq
        nlinarith
      nlinarith [norm_nonneg (((a / 2 : ℝ) : ℂ) - ((Real.sqrt (-Δ) / 2 : ℝ) : ℂ) * Complex.I)]

private lemma sum_pow_recurrence (α β : ℂ) (k : ℕ) :
    (α + β) * (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)) -
      α * β * (∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)) =
    ∑ j ∈ Finset.range (k + 3), α ^ j * β ^ (k + 2 - j) := by
  have h1 : α * (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)) =
      ∑ j ∈ Finset.range (k + 2), α ^ (j + 1) * β ^ (k + 2 - (j + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', Nat.succ_sub_succ]
    ring
  have h2 : β * (∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j)) =
      β ^ (k + 2) + α * β * (∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)) := by
    rw [Finset.sum_range_succ', mul_add, Finset.mul_sum, Finset.mul_sum]
    have h0 : β * (α ^ 0 * β ^ (k + 1 - 0)) = β ^ (k + 2) := by
      rw [pow_zero, one_mul, Nat.sub_zero, pow_succ', pow_succ']
      ring
    rw [add_comm, h0]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.succ_sub_succ, pow_succ']
    ring
  have h3 : (∑ j ∈ Finset.range (k + 3), α ^ j * β ^ (k + 2 - j)) =
      (∑ j ∈ Finset.range (k + 2), α ^ (j + 1) * β ^ (k + 2 - (j + 1))) + β ^ (k + 2) := by
    rw [Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
  rw [add_mul, h1, h2, h3]
  ring

private lemma recurrence_eq_sum (a q : ℝ) (x : ℕ → ℝ) (α β : ℂ)
    (hsum : α + β = (a : ℂ)) (hprod : α * β = (q : ℂ))
    (hx0 : x 0 = 1) (hx1 : x 1 = a)
    (hrec : ∀ k : ℕ, x (k + 2) = a * x (k + 1) - q * x k) (k : ℕ) :
    (x k : ℂ) = ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · simp [hx0]
    · rw [hx1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [← hsum, add_comm]
    · rw [hrec k, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
        ih (k + 1) (by omega), ih k (by omega), ← hsum, ← hprod]
      exact sum_pow_recurrence α β k

end EulerRecurrenceBound

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro a q x hq ha hx0 hx1 hrec k
  obtain ⟨α, β, hsum, hprod, hα, hβ⟩ := EulerRecurrenceBound.exists_roots_norm_le hq ha
  have hq0 : 0 ≤ q := by linarith
  have hxC := EulerRecurrenceBound.recurrence_eq_sum a q x α β hsum hprod hx0 hx1 hrec k
  have habs : |x k| = ‖(x k : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [habs, hxC]
  calc ‖∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j)‖
      ≤ ∑ j ∈ Finset.range (k + 1), ‖α ^ j * β ^ (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (k + 1), q ^ k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [norm_mul, norm_pow, norm_pow]
        calc ‖α‖ ^ j * ‖β‖ ^ (k - j)
            ≤ q ^ j * q ^ (k - j) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hα j)
                (pow_le_pow_left₀ (norm_nonneg _) hβ (k - j)) (by positivity) (by positivity)
          _ = q ^ (j + (k - j)) := (pow_add q j (k - j)).symm
          _ = q ^ k := by rw [Nat.add_sub_of_le hj_le]
    _ = ((k : ℝ) + 1) * q ^ k := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
