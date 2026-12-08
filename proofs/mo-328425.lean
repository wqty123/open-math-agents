import OMAStatements.S_mo_328425

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hs
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    simp only [QuotientGroup.map_mk] at hab
    rw [QuotientGroup.eq] at hab ⊢
    rw [h]
    simpa using hab
  · intro y
    obtain ⟨g, hg⟩ := hs y
    exact ⟨QuotientGroup.mk g, by simpa using hg⟩
