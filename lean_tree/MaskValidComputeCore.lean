import E19m.TerminalCompute

/-!
Pure executable validity checks for mask-list catalog states.  This file deliberately
avoids semantic imports so finite kernel artifacts stay lightweight.
-/

namespace MaskValidReflect

open E19Sat E19Atomic

/-- Pairwise mask linearity: every later line shares at most one vertex with the head. -/
def pairwiseLinearBits : List Nat → Bool
  | [] => true
  | b :: bs => bs.all (fun u => clear (b &&& u) == 0) && pairwiseLinearBits bs

def sizeRangeBits (bs : List Nat) : Bool :=
  bs.all fun b => decide (3 ≤ popc b) && decide (popc b ≤ 5)

/-- Direct executable validity check for a catalog state. -/
def validBlocksBits (bs : List Nat) : Bool :=
  wfBlocks bs && sizeRangeBits bs && decide (costL bs ≤ 23) && pairwiseLinearBits bs


end MaskValidReflect
