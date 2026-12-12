import Mathlib.Data.Finset.Basic

namespace SizeInterPassAlgebra

/-- Exact algebraic form of the tied-size intersection comparison.

`base i` is the intersection count of an existing tied line, `mb` is their maximum,
`cc` is the candidate intersection count, and `ic i` says whether line `i` intersects
the candidate.  The left-hand side is the literal line-by-line comparison.  The right-hand
side is the single-maximum form used by the bit-sliced kernel certificate. -/
theorem tied_pass_iff_single_maximum {n : Nat}
    (base : Fin n → Nat) (ic : Fin n → Bool) (tied : Fin n → Prop)
    [DecidablePred tied] (mb cc : Nat)
    (hmax : ∀ i, tied i → base i ≤ mb)
    (hexists : ∃ i, tied i ∧ base i = mb) :
    (∀ i, tied i → cc ≥ base i + (if ic i then 1 else 0)) ↔
      cc ≥ mb ∧ (cc ≠ mb ∨ ¬ ∃ i, tied i ∧ base i = mb ∧ ic i = true) := by
  constructor
  · intro hline
    constructor
    · rcases hexists with ⟨i, hti, hbi⟩
      have hi := hline i hti
      by_cases hic : ic i = true
      · have hii : (if ic i then 1 else 0) = 1 := by simp [hic]
        rw [hbi, hii] at hi
        omega
      · have hii : (if ic i then 1 else 0) = 0 := by
          simp [hic]
        rw [hbi, hii] at hi
        omega
    · by_cases hcc : cc = mb
      · right
        rintro ⟨i, hti, hbi, hic⟩
        have hi := hline i hti
        have hii : (if ic i then 1 else 0) = 1 := by simp [hic]
        rw [hbi, hii] at hi
        omega
      · left
        exact hcc
  · intro h i hti
    rcases h with ⟨hccmb, hstrict⟩
    have hbi : base i ≤ mb := hmax i hti
    by_cases hic : ic i = true
    · have hii : (if ic i then 1 else 0) = 1 := by simp [hic]
      rw [hii]
      by_cases hb : base i = mb
      · cases hstrict with
        | inl hne =>
            have hgt : cc > mb := by omega
            rw [hb]
            omega
        | inr hn =>
            exact False.elim (hn ⟨i, hti, hb, hic⟩)
      · have hlt : base i < mb := by omega
        omega
    · have hii : (if ic i then 1 else 0) = 0 := by simp [hic]
      rw [hii]
      omega

#print axioms tied_pass_iff_single_maximum

end SizeInterPassAlgebra
