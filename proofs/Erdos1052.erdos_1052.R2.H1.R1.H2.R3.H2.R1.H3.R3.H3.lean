import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R3

theorem L1 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → 0 < n ∧ Finset.prod n.primeFactors (fun p => 1 + p ^ n.factorization p) = 2 * n := by
  intro n hn
  obtain ⟨hnpos, hbalance⟩ :=
    OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hnpos.ne'] at hbalance
  exact ⟨hnpos, hbalance⟩

theorem L2 : ∀ (p e : ℕ), p.Prime → p ≠ 2 → 2 ∣ 1 + p ^ e := by
  intro p e hp hp2
  have hnd : ¬ 2 ∣ p := by
    intro hd
    rcases (Nat.dvd_prime hp).mp hd with h | h
    · omega
    · exact hp2 h.symm
  have hne : p % 2 ≠ 0 := by
    intro h
    exact hnd (Nat.dvd_of_mod_eq_zero h)
  have hpmod : p % 2 = 1 := by omega
  have hpow : p ^ e % 2 = 1 := by
    rw [Nat.pow_mod, hpmod]
    simp
  apply Nat.dvd_of_mod_eq_zero
  omega

theorem L3 : ∀ (S : Finset ℕ) (f : ℕ → ℕ) (n : ℕ), (∀ (p : ℕ), p ∈ S → 2 ∣ f p) → Finset.prod S f = 2 * n → ¬ 2 ∣ n → ∀ (p q : ℕ), p ∈ S → q ∈ S → p = q := by
  intro S f n heven hprod hn p q hp hq
  by_contra hpq
  have hsub : ({p, q} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hpair : Finset.prod ({p, q} : Finset ℕ) f ∣ Finset.prod S f := by
    apply Finset.prod_dvd_prod_of_subset
    exact hsub
  have hdiv : f p * f q ∣ Finset.prod S f := by
    simpa [Finset.prod_insert, hpq] using hpair
  have hfour : 2 * 2 ∣ 2 * n := by
    rw [← hprod]
    exact dvd_trans (mul_dvd_mul (heven p hp) (heven q hq)) hdiv
  obtain ⟨k, hk⟩ := hfour
  exact hn ⟨k, by omega⟩

theorem L4 : ∀ (n : ℕ), 0 < n → Finset.prod n.primeFactors (fun p => 1 + p ^ n.factorization p) = 2 * n → 2 ∣ n := by
  intro n hn hprod
  by_contra hodd
  have hmem : ∀ p ∈ n.primeFactors, p.Prime ∧ p ∣ n := by
    intro p hp
    have h := Nat.mem_primeFactors.mp hp
    first
    | exact ⟨h.1, h.2.1⟩
    | exact h
  have hEven : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    obtain ⟨hpPrime, hpDvd⟩ := hmem p hp
    apply L2 p (n.factorization p) hpPrime
    intro heq
    exact hodd (heq ▸ hpDvd)
  have hUnique :=
    L3 n.primeFactors (fun p => 1 + p ^ n.factorization p) n hEven hprod hodd
  by_cases hEmpty : n.primeFactors = ∅
  · simp only [hEmpty, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
    have hSingleton : n.primeFactors = {p} := by
      ext q
      simp only [Finset.mem_singleton]
      constructor
      · intro hq
        exact hUnique q p hq hp
      · intro hq
        simpa only [hq] using hp
    simp only [hSingleton, Finset.prod_singleton] at hprod
    obtain ⟨hpPrime, hpDvd⟩ := hmem p hp
    have hPowDvd : p ^ n.factorization p ∣ n :=
      (hpPrime.pow_dvd_iff_le_factorization hn.ne').2 le_rfl
    have hPowLe : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn hPowDvd
    have hpLe : p ≤ n := Nat.le_of_dvd hn hpDvd
    have hpTwo : 2 ≤ p := hpPrime.two_le
    omega

theorem L5 : ∀ (n : ℕ), n ≠ 0 → 2 ∣ n → 1 ≤ n.factorization 2 ∧ 2 ∈ n.primeFactors ∧ 2 ^ n.factorization 2 ∣ n := by
  intro n hn h₂
  have hpow (k : ℕ) : 2 ^ k ∣ n ↔ k ≤ n.factorization 2 := by
    apply Nat.Prime.pow_dvd_iff_le_factorization
    all_goals first | exact Nat.prime_two | exact hn
  refine ⟨(hpow 1).mp ?_, ?_, (hpow (n.factorization 2)).mpr le_rfl⟩
  · simpa only [pow_one] using h₂
  · simp [Nat.mem_primeFactors, Nat.prime_two, h₂, hn]

theorem L6 : ∀ (n a : ℕ), 1 ≤ a → 2 ^ a ∣ n → 2 ^ a + 1 ∣ 2 * n → 2 ^ a + 1 ∣ n / 2 ^ a := by
  intro n a ha hdiv hshift
  have heven : 2 ∣ 2 ^ a := by
    simpa only [pow_one] using (pow_dvd_pow (2 : ℕ) ha)
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    obtain ⟨k, hk⟩ := heven
    rintro ⟨l, hl⟩
    omega
  have hc : Nat.Coprime (2 ^ a + 1) 2 := by
    apply Nat.Coprime.symm
    first
    | exact Nat.prime_two.coprime_iff_not_dvd.mpr hodd
    | exact (Nat.prime_two.coprime_iff_not_dvd _).mpr hodd
  have hp : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) := by
    exact hc.pow_right (a + 1)
  have hcop : Nat.Coprime (2 ^ a + 1) (2 * 2 ^ a) := by
    simpa only [pow_succ'] using hp
  have hquot : 2 ^ a * (n / 2 ^ a) = n := by
    rw [Nat.mul_comm (2 ^ a) (n / 2 ^ a), Nat.div_mul_cancel hdiv]
  have hmul : 2 ^ a + 1 ∣ (2 * 2 ^ a) * (n / 2 ^ a) := by
    rwa [Nat.mul_assoc, hquot]
  first
  | exact hcop.dvd_of_dvd_mul_left hmul
  | exact hcop.dvd_of_dvd_mul_right hmul

theorem L7 : ∀ (n : ℕ), Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 ∧ 2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n hn
  obtain ⟨hpos, hprod⟩ := L1 n hn
  obtain ⟨ha, hmem, hpow⟩ := L5 n (ne_of_gt hpos) (L4 n hpos hprod)
  have hfactor : 1 + 2 ^ n.factorization 2 ∣
      Finset.prod n.primeFactors (fun p => 1 + p ^ n.factorization p) :=
    Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hmem
  rw [hprod, Nat.add_comm 1 (2 ^ n.factorization 2)] at hfactor
  exact ⟨ha, L6 n (n.factorization 2) ha hpow hfactor⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R3.H3 := by
  intro n hn
  exact L7 n hn
