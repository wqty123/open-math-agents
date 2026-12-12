import Mathlib.Data.Fintype.Basic

namespace E19ActiveRowSlice

/-- Reindex the first `n` active rows of an 11-row zero-padded artifact table.
Padding rows are outside the `Fin n` index type and therefore cannot enter family or
coverage semantics. -/
def activeRows11 (planes : Fin 11 → Fin 13 → Nat) (n : ℕ) (hn : n ≤ 11) :
    Fin n → Fin 13 → Nat :=
  fun i => planes ⟨i.1, Nat.lt_of_lt_of_le i.2 hn⟩

/-- Active row data for a parent with `lev` lines. -/
def parentActiveRows (planes : Fin 11 → Fin 13 → Nat) (lev : ℕ) (hlev : lev ≤ 11) :=
  activeRows11 planes lev hlev

/-- Active row data for a child with `lev+1` lines. -/
def childActiveRows (planes : Fin 11 → Fin 13 → Nat) (lev : ℕ) (hlev : lev + 1 ≤ 11) :=
  activeRows11 planes (lev + 1) hlev

#print axioms activeRows11

end E19ActiveRowSlice
