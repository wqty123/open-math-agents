import OMAReductions.R_BealConjecture_beal_conjecture_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H2_R1.H3 := by
  intro a b c r _ _ _ hab _ _ _ hc heq
  have key : ∀ x < 13, ∀ y < 13, (x ^ 4 + y ^ 4) % 13 = 0 ∨ (x ^ 4 + y ^ 4) % 13 = 7 ∨
      (x ^ 4 + y ^ 4) % 13 = 8 ∨ (x ^ 4 + y ^ 4) % 13 = 11 → x = 0 ∧ y = 0 := by decide +kernel
  rw [← heq, Nat.add_mod, Nat.pow_mod, Nat.pow_mod b, ← Nat.add_mod] at hc
  obtain ⟨h1, h2⟩ := key _ (a.mod_lt (by norm_num)) _ (b.mod_lt (by norm_num)) hc
  have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h1) (Nat.dvd_of_mod_eq_zero h2)
  rw [hab] at this
  omega
