import E19m.Bridge

/-!
Executable specification of the input-order strict-cyclic terminal oracle used by
`D13MP002`.  This file is a semantic reference: kernel implementations may use
bitpacked/batched versions, but must compute the same deterministic oracle.
-/

namespace E19CyclicTerminalOracle

open E19Atomic E19AtomicMask

/-- The pair mask endpoints `x,z`. -/
def pairMask (x z : Nat) : Nat := (1 <<< x) ||| (1 <<< z)

/-- Color `c` is cyclically admissible for transformed block `u` exactly when no
uncovered completion pair obstructs the modular color class. -/
def cyclicColorAllowed (n : Nat) (blocks : List Nat) (u c : Nat) : Bool :=
  (List.range n).all fun x =>
    !(u.testBit x) ||
      let z := (c + n - x) % n
      decide (z = x) || !(fits blocks (pairMask x z))

/-- Available colors in increasing numeric order. -/
def cyclicAvailColors (n : Nat) (blocks : List Nat) (u : Nat) : List Nat :=
  (List.range n).filter fun c => cyclicColorAllowed n blocks u c

/-- One deterministic input-order greedy step.  `assigned` contains exactly the
earlier input blocks and their colors. -/
def cyclicGreedyStep (n : Nat) (allblocks : List Nat) (u : Nat) (assigned : List (Nat × Nat)) : Option Nat :=
  match (cyclicAvailColors n allblocks u).filter (fun c =>
    assigned.all fun bu => decide ((u &&& bu.1) = 0) || decide (c ≠ bu.2)) with
  | [] => none
  | c :: _ => some c

/-- Input-order greedy assignment, packed five bits per original block index. -/
def cyclicGreedyGo (n : Nat) (allblocks : List Nat) (idx packed : Nat)
    (assigned : List (Nat × Nat)) : List Nat → Option Nat
  | [] => some packed
  | u :: us =>
    match cyclicGreedyStep n allblocks u assigned with
    | none => none
    | some c =>
      cyclicGreedyGo n allblocks (idx+1) (packed + (c <<< (5*idx))) ((u,c)::assigned) us

/-- The oracle used in `D13MP002`: relabel blocks by `w`, then input-order
first-fit colors with no reordering and no backtracking. -/
def cyclicOracle (n w : Nat) (blocks : List Nat) : Option Nat :=
  let tblocks := blocks.map (applyMaskPos n w)
  cyclicGreedyGo n tblocks 0 0 [] tblocks

/-- Soundness of the deterministic oracle.  The oracle output is untrusted and
rechecked by the existing `termRowOK` modular certificate checker. -/
theorem cyclicOracle_sound {n w : Nat} (hn : 0 < n) {blocks : List Nat}
    (h : (match cyclicOracle n w blocks with
          | some packed => termRowOK n w blocks packed
          | none => false) = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  exact E19AtomicMask.termRow_sound_oracle hn (cyclicOracle n) h

#print axioms cyclicOracle_sound

end E19CyclicTerminalOracle
