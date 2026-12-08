import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3

/-!
# Unitary Perfect Reconstruction from Squarefree Completion

Given odd `c`, `5 ≤ a`, and a finite set `S` of primes not dividing `b = 2^a * c` such that
`σ^*(b) * ∏_{p ∈ S} (1 + p) = 2 * b * ∏_{p ∈ S} p`, we show that `n = b * ∏_{p ∈ S} p`
satisfies `n.primeFactors = b.primeFactors ∪ S` (disjoint), `n.factorization 2 = a`,
`n.factorization p = 1` for all `p ∈ S`, and `∑_{d ∈ properUnitaryDivisors n} d = n`,
hence `Erdos1052.IsUnitaryPerfect n`.
-/

open Finset
open scoped BigOperators

private lemma sum_unitary_divisors_eq_prod {n : ℕ} (hpos : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := hpos.ne'
  set U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p ^ n.factorization p
  have hf_mem : ∀ S ∈ n.primeFactors.powerset, f S ∈ U := by
    intro S hS
    have hSsub : S ⊆ n.primeFactors := mem_powerset.mp hS
    have hfac : f S * f (n.primeFactors \ S) = n := by
      dsimp only [f]
      rw [mul_comm, prod_sdiff hSsub]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hdvd : f S ∣ n := ⟨f (n.primeFactors \ S), hfac.symm⟩
    have hfpos : 0 < f S := prod_pos fun p hp =>
      pow_pos (Nat.prime_of_mem_primeFactors (hSsub hp)).pos _
    have hdiv : n / f S = f (n.primeFactors \ S) := by
      conv_lhs => rw [← hfac]
      exact Nat.mul_div_cancel_left _ hfpos
    have hcop : (f S).Coprime (n / f S) := by
      rw [hdiv]
      refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
      have hp' := Nat.prime_of_mem_primeFactors (hSsub hp)
      have hq' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hq).1
      have hne : p ≠ q := fun h => (mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp'.coprime_iff_not_dvd).mpr fun h => hne ((hq'.dvd_iff_eq hp'.ne_one).mp h).symm).pow _ _
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn0⟩, hcop⟩
  have hf_pf : ∀ S, S ⊆ n.primeFactors → (f S).primeFactors = S := by
    intro S hS
    ext p
    have hf0 : f S ≠ 0 := (prod_pos fun q hq =>
      pow_pos (Nat.prime_of_mem_primeFactors (hS hq)).pos _).ne'
    simp only [Nat.mem_primeFactors, ne_eq, hf0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      have hqp : p ∣ q := hp.dvd_of_dvd_pow hq
      have hqprime := Nat.prime_of_mem_primeFactors (hS hqS)
      exact ((hqprime.dvd_iff_eq hp.ne_one).mp hqp) ▸ hqS
    · intro hpS
      have hp := Nat.prime_of_mem_primeFactors (hS hpS)
      have hpos_e : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn0
        (Nat.dvd_of_mem_primeFactors (hS hpS))
      exact ⟨hp, dvd_trans (dvd_pow_self p hpos_e.ne') (dvd_prod_of_mem _ hpS)⟩
  have hf_inj : ∀ S₁ ∈ n.primeFactors.powerset, ∀ S₂ ∈ n.primeFactors.powerset,
      f S₁ = f S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ h
    rw [← hf_pf S₁ (mem_powerset.mp hS₁), ← hf_pf S₂ (mem_powerset.mp hS₂), h]
  have hf_surj : ∀ d ∈ U, ∃ S ∈ n.primeFactors.powerset, f S = d := by
    intro d hd
    simp only [U, mem_filter, Nat.mem_divisors] at hd
    rcases hd with ⟨⟨hdvd, _⟩, hcop⟩
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hdvd hpos)
    refine ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hdvd hn0), ?_⟩
    dsimp only [f]
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hq0 : n / d ≠ 0 := by intro h; rw [h, mul_zero] at hmul; exact hn0 hmul.symm
    have hcongr : ∀ p ∈ d.primeFactors, p ^ n.factorization p = p ^ d.factorization p := by
      intro p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
      have hpnd : ¬ p ∣ n / d := fun h => hp'.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hfeq : n.factorization p = d.factorization p := by
        rw [← hmul, Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hpnd, add_zero]
      rw [hfeq]
    rw [prod_congr rfl hcongr]
    exact Nat.prod_factorization_pow_eq_self hd0
  have hbij : ∑ S ∈ n.primeFactors.powerset, f S = ∑ d ∈ U, d :=
    sum_nbij f hf_mem hf_inj hf_surj (fun _ _ => rfl)
  rw [← hbij]
  have hpoa := prod_one_add (s := n.primeFactors) (f := fun p => p ^ n.factorization p)
  simpa [f, add_comm] using hpoa.symm

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R3.H1 := by
  intro c a S hc ha hS hbal
  set b := 2 ^ a * c
  set P := ∏ p ∈ S, p
  set n := b * P
  have hc0 : c ≠ 0 := by
    obtain ⟨k, rfl⟩ := hc; omega
  have hb0 : b ≠ 0 := by positivity
  have hP0 : P ≠ 0 := (prod_pos fun p hp => (hS p hp).1.pos).ne'
  have hn0 : n ≠ 0 := mul_ne_zero hb0 hP0
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hP_pf : P.primeFactors = S := by
    ext p
    simp only [Nat.mem_primeFactors, ne_eq, hP0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hp, hdvd⟩
      obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd hdvd
      exact ((hS q hqS).1.dvd_iff_eq hp.ne_one).mp hpq ▸ hqS
    · intro hpS
      exact ⟨(hS p hpS).1, dvd_prod_of_mem _ hpS⟩
  have hP_fac : ∀ p ∈ S, P.factorization p = 1 := by
    intro p hp
    rw [Nat.factorization_prod (fun q hq => (hS q hq).1.ne_zero), Finsupp.finsetSum_apply]
    rw [sum_eq_single p]
    · exact Nat.Prime.factorization_self (hS p hp).1
    · intro q hq hqp
      rw [(hS q hq).1.factorization, Finsupp.single_eq_of_ne hqp.symm]
    · intro hnp; exact absurd hp hnp
  have hdisj : Disjoint b.primeFactors S := by
    rw [disjoint_left]
    intro p hpb hpS
    exact (hS p hpS).2 (Nat.dvd_of_mem_primeFactors hpb)
  have hn_pf : n.primeFactors = b.primeFactors ∪ S := by
    rw [Nat.primeFactors_mul hb0 hP0, hP_pf]
  have hn_fac_b : ∀ q ∈ b.primeFactors, n.factorization q = b.factorization q := by
    intro q hqb
    have hq_notS : q ∉ S := disjoint_left.mp hdisj hqb
    have hq_ndvdP : ¬ q ∣ P := fun hd =>
      hq_notS (hP_pf ▸ Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hqb, hd, hP0⟩)
    rw [Nat.factorization_mul hb0 hP0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hq_ndvdP, add_zero]
  have hn_fac_S : ∀ p ∈ S, n.factorization p = 1 := by
    intro p hp
    rw [Nat.factorization_mul hb0 hP0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hS p hp).2, zero_add, hP_fac p hp]
  have h2_ndvd_c : ¬ 2 ∣ c := by
    obtain ⟨k, rfl⟩ := hc; omega
  have hb_fac2 : b.factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_two, mul_one,
      Nat.factorization_eq_zero_of_not_dvd h2_ndvd_c, add_zero]
  have h2_mem_b : 2 ∈ b.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_two, ?_, hb0⟩
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c
  have hn_fac2 : n.factorization 2 = a := by
    rw [hn_fac_b 2 h2_mem_b, hb_fac2]
  have hn_prod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    rw [hn_pf, prod_union hdisj]
    have h1 : ∏ q ∈ b.primeFactors, (1 + q ^ n.factorization q) =
        ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q) :=
      prod_congr rfl fun q hq => by rw [hn_fac_b q hq]
    have h2 : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (1 + p) :=
      prod_congr rfl fun p hp => by rw [hn_fac_S p hp, pow_one]
    rw [h1, h2, hbal]
    ring
  have hup : Erdos1052.IsUnitaryPerfect n := by
    refine ⟨?_, hn_pos⟩
    set U : Finset ℕ := n.divisors.filter (fun d => d.Coprime (n / d))
    have hmem_n : n ∈ U := by
      simp [U, Nat.mem_divisors, hn0, Nat.div_self hn_pos]
    have hproper : Erdos1052.properUnitaryDivisors n = U.erase n := by
      ext d
      simp only [Erdos1052.properUnitaryDivisors, U, mem_erase, mem_filter, mem_Ico, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, hdlt⟩, hdvd, hcop⟩
        exact ⟨hdlt.ne, ⟨hdvd, hn0⟩, hcop⟩
      · rintro ⟨hdne, ⟨hdvd, _⟩, hcop⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hn_pos, lt_of_le_of_ne (Nat.le_of_dvd hn_pos hdvd) hdne⟩,
          hdvd, hcop⟩
    have hsumU : ∑ d ∈ U, d = 2 * n := (sum_unitary_divisors_eq_prod hn_pos).trans hn_prod
    have h1 := add_sum_erase U (fun d => d) hmem_n
    rw [← hproper, hsumU] at h1
    omega
  exact ⟨hup, hn_fac2, hn_fac_S⟩
