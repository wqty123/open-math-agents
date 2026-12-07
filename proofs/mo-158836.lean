import OMAStatements.S_mo_158836

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_158836.main := by
  intro p k hp hk x
  haveI : Fact p.Prime := ⟨hp⟩
  simp only [Algebra.trace_self, LinearMap.id_coe, id_eq]
  constructor
  · exact fun h => h.1
  · rintro rfl
    exact ⟨rfl, zero_pow (Nat.ne_of_gt hk)⟩
