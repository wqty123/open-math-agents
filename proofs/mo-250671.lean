import OMAStatements.S_mo_250671

-- Adapted from the Apache-2.0 open batch PR #185578 by xor2k.

theorem OMA.solution : type_of% @OMA.S_mo_250671.main := by
  intro a b c
  have h4 : (4 : ZMod 4) = 0 := rfl
  have hcast : ((b ^ 2 - 4 * a * c : ℤ) : ZMod 4) = (b : ZMod 4) ^ 2 := by
    push_cast
    rw [h4]
    ring
  rw [hcast]
  have hsq : ∀ x : ZMod 4, x ^ 2 = 0 ∨ x ^ 2 = 1 := by decide
  exact hsq (b : ZMod 4)
