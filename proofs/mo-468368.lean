import OMAStatements.S_mo_468368

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  have hT := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
  set ρ := spectralRadius ℂ A with hρdef
  have hle : ρ ≤ ENNReal.ofReal ‖A‖ := by
    refine le_of_tendsto hT (Filter.eventually_atTop.2 ⟨1, fun m hm => ?_⟩)
    apply ENNReal.ofReal_le_ofReal
    calc ‖A ^ m‖ ^ (1 / (m : ℝ)) ≤ (‖A‖ ^ m) ^ (1 / (m : ℝ)) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_pow_le' A (by omega)) (by positivity)
      _ = ‖A‖ := by rw [one_div, Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)]
  have hρne : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  constructor
  · intro h
    have hρlt : ρ < ENNReal.ofReal ‖A‖ := by
      rw [← ENNReal.ofReal_toReal hρne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a := ρ)])).2
        (by linarith)
    obtain ⟨m, hm⟩ := ((hT.eventually (gt_mem_nhds hρlt)).and (Filter.eventually_ge_atTop 1)).exists
    refine ⟨m, by omega, ?_⟩
    have h1 : ‖A ^ m‖ ^ (1 / (m : ℝ)) < ‖A‖ := (ENNReal.ofReal_lt_ofReal_iff'.1 hm.1).1
    have := pow_lt_pow_left₀ h1 (by positivity) (by omega : m ≠ 0)
    rwa [one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) (by omega)] at this
  · rintro ⟨n, hn, h⟩
    have hsub : Filter.Tendsto (fun k : ℕ => k * n) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hn) Filter.tendsto_id
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hb : ρ ≤ ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) := by
      refine le_of_tendsto (hT.comp hsub) (Filter.eventually_atTop.2 ⟨1, fun k hk => ?_⟩)
      simp only [Function.comp_apply]
      apply ENNReal.ofReal_le_ofReal
      have hk' : 0 < k := by omega
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk'.ne'
      calc ‖A ^ (k * n)‖ ^ (1 / ((k * n : ℕ) : ℝ)) ≤ (‖A ^ n‖ ^ k) ^ (1 / ((k * n : ℕ) : ℝ)) := by
            apply Real.rpow_le_rpow (norm_nonneg _) _ (by positivity)
            rw [mul_comm, pow_mul]
            exact norm_pow_le' _ hk'
        _ = ‖A ^ n‖ ^ (1 / (n : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
            congr 1
            push_cast
            field_simp
    have hlt : ‖A ^ n‖ ^ (1 / (n : ℝ)) < ‖A‖ := by
      have := Real.rpow_lt_rpow (norm_nonneg _) h (by positivity : (0 : ℝ) < 1 / (n : ℝ))
      rw [one_div] at this ⊢
      rwa [Real.pow_rpow_inv_natCast (norm_nonneg _) (by omega)] at this
    have := ENNReal.toReal_le_of_le_ofReal (by positivity) hb
    linarith
