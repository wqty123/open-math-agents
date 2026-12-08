import OMAStatements.S_oeis_a395721

open OMA.S_oeis_a395721 UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a395721.main := by
  intro n _ h
  dsimp only [a]
  split <;> try rfl
  rename_i H
  obtain ⟨k,hk⟩ := H
  obtain ⟨hp,a,b⟩ := (Finset.mem_filter.mp hk).2
  have E (x : ℕ) (hx : x ≠ 0) (d : radical x ∣ squarefreeTerm n) :=
    mt (fun t => ((dvd_radical_iff_of_irreducible Nat.prime_two hx).2 t).trans d) h.not_two_dvd_nat
  have := E k (by omega) a
  have := E _ (by omega) b
  omega
