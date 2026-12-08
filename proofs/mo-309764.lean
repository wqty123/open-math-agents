import OMAStatements.S_mo_309764

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨by simp [v], by norm_num [v], fun x hx => ?_, fun x y => ?_⟩
  · simp only [v]
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  · simp only [v, Real.dist_eq]
    rw [show 1 - |x-1| - (1 - |y-1|) = |y-1| - |x-1| by ring]
    calc _ ≤ |(y-1) - (x-1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |x - y| := by rw [show (y-1) - (x-1) = -(x-y) by ring, abs_neg]
