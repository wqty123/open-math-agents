import OMAStatements.S_mo_218546

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hz1 : (1 - z) ≠ 0 := by
    intro h0
    have : z = 1 := by linear_combination -h0
    rw [this] at hz
    simp at hz
  have hN : 0 < Complex.normSq (1 - z) := Complex.normSq_pos.mpr hz1
  rw [mul_div_assoc, Complex.I_mul_im, Complex.div_re, ← add_div]
  apply div_pos _ hN
  rw [Complex.normSq_apply] at hz
  simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
    Complex.sub_im]
  nlinarith
