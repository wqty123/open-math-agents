import E19m.TerminalCompute

/-!
Pure computational definitions for the size/intersection mask scan.
This file imports only the pure computational mask/permutation library, so kernel
certificate chunks do not pay the Mathlib/semantic-environment cost.
-/

namespace SizeInterMaskCompute

open E19Sat E19Atomic

/-- Mask-level intersection count of a candidate against a block list. -/
def candInterCountMask (bs : List Nat) (b : Nat) : Nat :=
  (bs.map fun m => if (m &&& b) != 0 then 1 else 0).sum

/-- Mask-level base intersection count of one existing line against all distinct other
lines.  Since scan lines are nonempty, this is the inclusive count minus the unique
self-hit; well-formed scan states have no duplicate masks. -/
def baseInterCountMask (bs : List Nat) (m : Nat) : Nat :=
  candInterCountMask bs m - 1

def maxSizeMask : List Nat → Nat
  | [] => 0
  | m :: ms => max (popc m) (maxSizeMask ms)

/-- Exact mask implementation of the size/intersection deletion-scan arithmetic. -/
def passSizeInterMask (bs : List Nat) (b : Nat) : Bool :=
  let sz := popc b
  let mx := maxSizeMask bs
  if sz < mx then false
  else if mx < sz then true
  else
    let cc := candInterCountMask bs b
    bs.all fun m =>
      if popc m = sz then
        decide (cc ≥ baseInterCountMask bs m + (if (m &&& b) != 0 then 1 else 0))
      else true

/-- Efficient exact scan predicate on masks.  Unlike direct Finset decidability, this
uses only small Nat intersections, counts, list folds and arithmetic comparisons. -/
def quickScanMask (bs : List Nat) (bc : Nat × Nat) : Bool :=
  let b := bc.1
  decide (b < 8192) &&
  decide (3 ≤ popc b) &&
  decide (popc b ≤ 5) &&
  decide (bc.2 = costof (popc b)) &&
  (!bs.contains b) &&
  bs.all (fun u => clear (b &&& u) == 0) &&
  decide (costL bs + bc.2 ≤ 23) &&
  passSizeInterMask bs b



end SizeInterMaskCompute
