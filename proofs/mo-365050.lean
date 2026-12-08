import OMAStatements.S_mo_365050

namespace OMA.S_mo_365050_Proof

open OMA.S_mo_365050 Filter Topology

private lemma wealth_pos {n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (w : Fin n → Bool) (k : ℕ) : 0 < wealth a b w k := by
  unfold wealth
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact ha
  · exact hb
  · exact one_pos

private lemma wealth_zero {n : ℕ} (a b : ℝ) (w : Fin n → Bool) :
    wealth a b w 0 = 1 := by
  simp [wealth]

private lemma wealth_eq_fin_prod {n : ℕ} (a b : ℝ) (w : Fin n → Bool) :
    wealth a b w n = ∏ i : Fin n, (if w i then a else b) := by
  unfold wealth
  rw [← Fin.prod_univ_eq_prod_range (fun i => if h : i < n then (if w ⟨i, h⟩ then a else b) else 1)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp [i.isLt]

private lemma wealth_last_step {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (w : Fin n → Bool) :
    wealth a b w n ≤ b * wealth a b w (n - 1) := by
  have hn_eq : n = (n - 1) + 1 := by omega
  have hprod : wealth a b w n =
      wealth a b w (n - 1) * (if w ⟨n - 1, by omega⟩ then a else b) := by
    unfold wealth
    rw [show Finset.range n = Finset.range ((n - 1) + 1) from congrArg Finset.range hn_eq,
      Finset.prod_range_succ]
    have hlt : n - 1 < n := by omega
    simp [hlt]
  rw [hprod]
  have hw_pos : 0 < wealth a b w (n - 1) := wealth_pos ha (lt_trans ha hab) w (n - 1)
  have hfac : (if w ⟨n - 1, by omega⟩ then a else b) ≤ b := by
    split_ifs
    · exact le_of_lt hab
    · exact le_rfl
  nlinarith

private lemma guessedNormalizer_eq (a b : ℝ) (n : ℕ) :
    guessedNormalizer a b n = ((a⁻¹ + b⁻¹) / 2) ^ n := by
  unfold guessedNormalizer
  have hterm : ∀ w : Fin n → Bool,
      1 / wealth a b w n = ∏ i : Fin n, (if w i then a⁻¹ else b⁻¹) := by
    intro w
    rw [wealth_eq_fin_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    split_ifs <;> rfl
  simp_rw [hterm]
  have hsum : (∑ w : Fin n → Bool, ∏ i : Fin n, (if w i then a⁻¹ else b⁻¹)) =
      ∏ _i : Fin n, (a⁻¹ + b⁻¹) := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : Bool) => if x then a⁻¹ else b⁻¹)]
    refine Finset.prod_congr rfl (fun _ _ => ?_)
    simp
  rw [hsum, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]

private lemma quotientExpectation_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    0 ≤ quotientExpectation a b n := by
  unfold quotientExpectation
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro w _
  exact div_nonneg (le_of_lt (wealth_pos ha hb w n)) (sq_nonneg _)

private lemma quotientExpectation_le {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {n : ℕ} (hn : 2 ≤ n) :
    quotientExpectation a b n ≤ b / 4 := by
  have hb : 0 < b := lt_trans ha hab
  unfold quotientExpectation
  have heach : ∀ w : Fin n → Bool,
      wealth a b w n / (∑ k ∈ Finset.range n, wealth a b w k) ^ 2 ≤ b / 4 := by
    intro w
    have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h1_mem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h01 : (0 : ℕ) ≠ n - 1 := by omega
    have hsub : ({0, n - 1} : Finset ℕ) ⊆ Finset.range n := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact h0_mem
      · exact h1_mem
    have hsum_ge : 1 + wealth a b w (n - 1) ≤ ∑ k ∈ Finset.range n, wealth a b w k := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => le_of_lt (wealth_pos ha hb w k))
      rw [Finset.sum_pair h01, wealth_zero] at hle
      exact hle
    have hw1_pos : 0 < wealth a b w (n - 1) := wealth_pos ha hb w (n - 1)
    have hsum_pos : 0 < ∑ k ∈ Finset.range n, wealth a b w k := by linarith
    have hsq_ge : 4 * wealth a b w (n - 1) ≤ (∑ k ∈ Finset.range n, wealth a b w k) ^ 2 := by
      have h1 : (1 + wealth a b w (n - 1)) ^ 2 ≤ (∑ k ∈ Finset.range n, wealth a b w k) ^ 2 := by
        nlinarith
      have h2 : 4 * wealth a b w (n - 1) ≤ (1 + wealth a b w (n - 1)) ^ 2 := by
        nlinarith [sq_nonneg (1 - wealth a b w (n - 1))]
      linarith
    have hlast := wealth_last_step (by omega) ha hab w
    rw [div_le_div_iff₀ (sq_pos_of_pos hsum_pos) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hsum_le : (∑ w : Fin n → Bool,
      wealth a b w n / (∑ k ∈ Finset.range n, wealth a b w k) ^ 2) ≤
      (2 : ℝ) ^ n * (b / 4) := by
    calc ∑ w : Fin n → Bool, wealth a b w n / (∑ k ∈ Finset.range n, wealth a b w k) ^ 2
        ≤ ∑ _w : Fin n → Bool, (b / 4) := Finset.sum_le_sum (fun w _ => heach w)
      _ = (Fintype.card (Fin n → Bool) : ℝ) * (b / 4) := by simp
      _ = (2 : ℝ) ^ n * (b / 4) := by simp [Fintype.card_bool]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
  linarith

private theorem disproof_aux : ¬ (type_of% @OMA.S_mo_365050.main) := by
  intro hmain
  obtain ⟨c, hc_pos, htend⟩ := hmain (1 / 2) 3 (by norm_num) (by norm_num) (by norm_num)
  have htend0 : Tendsto
      (fun n : ℕ => quotientExpectation (1 / 2) 3 n / guessedNormalizer (1 / 2) 3 n)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ => (3 / 4 : ℝ) * ((6 / 7 : ℝ) ^ n)) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ => (6 / 7 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hmul := hpow.const_mul (3 / 4 : ℝ)
      simpa [mul_zero] using hmul
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards with n
      have hnum := quotientExpectation_nonneg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3) n
      have hden : 0 < guessedNormalizer (1 / 2) 3 n := by
        rw [guessedNormalizer_eq]
        norm_num
      exact div_nonneg hnum (le_of_lt hden)
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hnum := quotientExpectation_le (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 3) hn
      have hden : guessedNormalizer (1 / 2) 3 n = (7 / 6 : ℝ) ^ n := by
        rw [guessedNormalizer_eq]
        norm_num
      rw [hden]
      have hpow_pos : (0 : ℝ) < (7 / 6 : ℝ) ^ n := by positivity
      have hrew : (3 / 4 : ℝ) * (6 / 7 : ℝ) ^ n = (3 / 4 : ℝ) / (7 / 6 : ℝ) ^ n := by
        rw [show (3 / 4 : ℝ) / (7 / 6 : ℝ) ^ n = (3 / 4 : ℝ) * ((7 / 6 : ℝ) ^ n)⁻¹ from
          div_eq_mul_inv _ _, ← inv_pow]
        norm_num
      rw [hrew]
      exact div_le_div_of_nonneg_right hnum (le_of_lt hpow_pos)
  have hc0 : c = 0 := tendsto_nhds_unique htend htend0
  linarith

end OMA.S_mo_365050_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365050.main) :=
  OMA.S_mo_365050_Proof.disproof_aux
