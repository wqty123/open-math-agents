import E19m.ValidBiglineCostReflection
import Mathlib.Tactic

open Finset E19Atomic E19AtomicMask E19Sat
open E19ValidBlocksBitsReflection
open E19ValidBiglineCostReflection

namespace E19CatalogStateListReflection

/-- Executable validation of every encoded catalog state row. -/
def catalogStatesValidBits (rows : List (List ℕ)) : Bool :=
  rows.all validBlocksBits

/-- Exact row-by-row catalog validity reflection.  Well-formedness is kept explicitly
because it is an encoding property invisible to the decoded Finset semantics. -/
theorem catalogStatesValidBits_iff (rows : List (List ℕ)) :
    catalogStatesValidBits rows = true ↔
      ∀ bs ∈ rows, wfBlocks bs = true ∧
        ValidBiglineCost (bs.toFinset.image (decode 13)) := by
  unfold catalogStatesValidBits
  rw [List.all_eq_true]
  constructor
  · intro h bs hbs
    have hb := h bs hbs
    have hwf : wfBlocks bs = true := by
      simp only [validBlocksBits, Bool.and_eq_true] at hb
      exact hb.1.1.1
    exact ⟨hwf, (validBlocksBits_iff_validBiglineCost hwf).mp hb⟩
  · intro h bs hbs
    rcases h bs hbs with ⟨hwf, hv⟩
    exact (validBlocksBits_iff_validBiglineCost hwf).mpr hv

/-- Root membership check for an explicit catalog row list. -/
def catalogHasRootBits (rows : List (List ℕ)) : Bool :=
  rows.contains []

theorem catalogHasRootBits_iff (rows : List (List ℕ)) :
    catalogHasRootBits rows = true ↔ [] ∈ rows := by
  unfold catalogHasRootBits
  rw [List.contains_iff_mem]

#print axioms catalogStatesValidBits_iff
#print axioms catalogHasRootBits_iff

end E19CatalogStateListReflection
