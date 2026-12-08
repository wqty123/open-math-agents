import OMAStatements.S_oeis_a395754

open OMA.S_oeis_a395754 UniqueFactorizationMonoid

theorem OMA.solution : type_of% @OMA.S_oeis_a395754.main := by
  intro n _ h
  apply Finset.card_filter_eq_zero_iff.2
  rintro k _ ⟨hk, a, b⟩
  have H (x : ℕ) (hx : x ≠ 0) (d : radical x ∣ squarefreeTerm n) :=
    mt (fun t => ((dvd_radical_iff_of_irreducible Nat.prime_two hx).2 t).trans d) h.not_two_dvd_nat
  have := H k (by omega) a
  have := H _ (by omega) b
  omega
