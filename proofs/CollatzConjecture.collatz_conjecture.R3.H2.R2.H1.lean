import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R2

/-! A bounded predecessor construction for numbers coprime to three. -/

open CollatzConjecture

private theorem step_even (n : ℕ) (h : n % 2 = 0) :
    collatzStep n = n / 2 := by
  simp [collatzStep, Nat.even_iff.mpr h]

private theorem step_odd (n : ℕ) (h : n % 2 = 1) :
    collatzStep n = 3 * n + 1 := by
  have hodd : ¬ Even n := by rw [Nat.even_iff]; omega
  simp [collatzStep, hodd]

/-- An input in the required class reaches 5 modulo 9 after four steps. -/
private theorem four_steps (q : ℕ) : collatzStep^[4] (24 * q + 13) = 9 * q + 5 := by
  have h₁ : collatzStep (24 * q + 13) = 72 * q + 40 := by
    rw [step_odd _ (by omega)]
    omega
  have h₂ : collatzStep (72 * q + 40) = 36 * q + 20 := by
    rw [step_even _ (by omega)]
    omega
  have h₃ : collatzStep (36 * q + 20) = 18 * q + 10 := by
    rw [step_even _ (by omega)]
    omega
  have h₄ : collatzStep (18 * q + 10) = 9 * q + 5 := by
    rw [step_even _ (by omega)]
    omega
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, h₁, h₂, h₃, h₄]

private theorem iterated_halving (j a : ℕ) : collatzStep^[j] (2 ^ j * a) = a := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hform : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by rw [pow_succ]; ring
      rw [Function.iterate_succ_apply, hform, step_even _ (by omega)]
      simpa using ih

/-- In the six invertible classes modulo 9, doubling reaches class 5
in at most five doublings. -/
private theorem double_to_five (a : ℕ) (ha : ¬ 3 ∣ a) :
    ∃ j ≤ 5, (2 ^ j * a) % 9 = 5 := by
  rw [Nat.dvd_iff_mod_eq_zero] at ha
  have hr : a % 9 = 1 ∨ a % 9 = 2 ∨ a % 9 = 4 ∨
      a % 9 = 5 ∨ a % 9 = 7 ∨ a % 9 = 8 := by omega
  rcases hr with h | h | h | h | h | h
  · exact ⟨5, by decide, by norm_num <;> omega⟩
  · exact ⟨4, by decide, by norm_num <;> omega⟩
  · exact ⟨3, by decide, by norm_num <;> omega⟩
  · exact ⟨0, by decide, by simpa using h⟩
  · exact ⟨1, by decide, by norm_num <;> omega⟩
  · exact ⟨2, by decide, by norm_num <;> omega⟩

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2.H1 := by
  intro a _ ha
  obtain ⟨j, hj, hr⟩ := double_to_five a ha
  let q := 2 ^ j * a / 9
  have hq : 9 * q + 5 = 2 ^ j * a := by
    dsimp [q]
    omega
  refine ⟨24 * q + 13, j + 4, by omega, by omega, ?_⟩
  rw [Function.iterate_add_apply, four_steps, hq, iterated_halving]
