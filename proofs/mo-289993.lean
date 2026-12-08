import OMAStatements.S_mo_289993

theorem OMA.solution : type_of% @OMA.S_mo_289993.main := by
  intro ε hε
  have hε0 : ε ≠ 0 := hε.ne'
  refine ⟨4 / (3 * ε), ε / 2, by positivity, by linarith, ?_, ?_, ?_⟩
  · exact ((hasDerivAt_pow 2 (0:ℝ)).sub ((hasDerivAt_pow 3 (0:ℝ)).const_mul (4 / (3 * ε)))).congr_deriv
      (by norm_num)
  · refine ((hasDerivAt_pow 2 (ε / 2)).sub
      ((hasDerivAt_pow 3 (ε / 2)).const_mul (4 / (3 * ε)))).congr_deriv ?_
    rw [show (2:ℕ) - 1 = 1 from rfl, show (3:ℕ) - 1 = 2 from rfl]
    push_cast
    field_simp
    ring
  · exact (((hasDerivAt_id' (0:ℝ)).const_mul 2).sub
      ((hasDerivAt_pow 2 (0:ℝ)).const_mul (3 * (4 / (3 * ε))))).congr_deriv (by norm_num)
