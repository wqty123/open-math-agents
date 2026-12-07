import OMAStatements.S_mo_458564

-- Adapted from the Apache-2.0 open batch PR #187411 by xor2k.

open OMA.S_mo_458564

theorem OMA.solution : type_of% @OMA.S_mo_458564.main := by
  intro R _ _ I
  first
  | obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
    change e * e = e at he
    exact ⟨e, he, hspan⟩
  | obtain ⟨J, hIJ⟩ := exists_isCompl (I : Submodule R R)
    have hOne : (1 : R) ∈ (I : Submodule R R) ⊔ J := by
      rw [hIJ.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.mp hOne
    have hmul : ∀ x ∈ I, x * e = x := by
      intro x hx
      have hdiff : x - x * e = x * f := by
        calc
          x - x * e = x * (e + f) - x * e := by rw [hef, mul_one]
          _ = x * f := by
            rw [mul_add]
            abel
      have hJ : x - x * e ∈ J := by
        rw [hdiff]
        exact J.smul_mem x hf
      have hmem : x - x * e ∈ (I : Submodule R R) ⊓ J :=
        Submodule.mem_inf.mpr ⟨I.sub_mem hx (I.mul_mem_left x he), hJ⟩
      rw [hIJ.inf_eq_bot] at hmem
      exact (sub_eq_zero.mp (Submodule.mem_bot.mp hmem)).symm
    refine ⟨e, hmul e he, le_antisymm ?_ ?_⟩
    · intro x hx
      exact Ideal.mem_span_singleton'.mpr ⟨x, hmul x hx⟩
    · exact Ideal.span_singleton_le_iff_mem.mpr he
