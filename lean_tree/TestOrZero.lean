import Mathlib.Tactic

theorem lor_eq_zero_iff {a b:Nat}: a|||b=0 ↔ a=0 ∧ b=0 := by
  constructor
  · intro h
    constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
    · have hi := congrArg (fun x:Nat => x.testBit i) h
      rw [Nat.testBit_or] at hi
      simp at hi
      exact by simpa using hi.1
    · have hi := congrArg (fun x:Nat => x.testBit i) h
      rw [Nat.testBit_or] at hi
      simp at hi
      exact by simpa using hi.2
  · intro h
    rw [h.1,h.2]
    rfl

#print axioms lor_eq_zero_iff
