import Mathlib.Tactic

namespace E19TiedPassAlgebra

/-- Exact finite-index algebra behind the packed scan test.

`base` is the parent intersection count of a tied line, `hit` says whether that line
intersects the inserted candidate, and `mb` is the maximum base count.  The scan formula
`(cc > mb) ∨ (cc = mb ∧ no-hit-among-argmax)` is exactly the pointwise condition
`base i + hit i ≤ cc` for every tied line. -/
theorem scanPass_formula_iff_all_updated {n : ℕ}
    (base : Fin n → ℕ) (hit : Fin n → Bool) (mb cc : ℕ)
    (hmax : ∀ i : Fin n, base i ≤ mb)
    (hargmax : ∃ i : Fin n, base i = mb) :
    ((cc > mb) ∨ (cc = mb ∧ ¬ ∃ i : Fin n, base i = mb ∧ hit i = true)) ↔
      ∀ i : Fin n, base i + (if hit i then 1 else 0) ≤ cc := by
  constructor
  · intro hp i
    have hbi := hmax i
    have hhit : (if hit i then 1 else 0) ≤ 1 := by
      cases hit i <;> simp
    cases hp with
    | inl hgt =>
        omega
    | inr heqhit =>
        rcases heqhit with ⟨hcc, hnohit⟩
        by_cases hi : base i = mb
        · have hnot : hit i ≠ true := by
            intro ht
            exact hnohit ⟨i, hi, ht⟩
          have hfalse : hit i = false := by
            cases hb : hit i
            · rfl
            · exact False.elim (hnot hb)
          simp [hfalse]
          omega
        · have hlt : base i < mb := Nat.lt_of_le_of_ne hbi hi
          omega
  · intro hall
    rcases hargmax with ⟨k,hk⟩
    by_cases hex : ∃ i : Fin n, base i = mb ∧ hit i = true
    · rcases hex with ⟨i,hib,hih⟩
      have hiupd := hall i
      have hval : (if hit i then 1 else 0) = 1 := by simp [hih]
      left
      omega
    · have hbasecc : mb ≤ cc := by
        have hkupd := hall k
        have hle1 : (if hit k then 1 else 0) ≤ 1 := by cases hit k <;> simp
        omega
      by_cases hgt : cc > mb
      · exact Or.inl hgt
      · right
        constructor
        · omega
        · exact hex

#print axioms scanPass_formula_iff_all_updated

end E19TiedPassAlgebra
