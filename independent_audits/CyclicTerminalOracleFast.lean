import E19m.Bridge

/-!
Optimized executable specification of the strict-cyclic terminal oracle used by
`D13MP002`/`D13MP003`.  It uses the exact safe-color bitmask transformation
validated against all 7,157,240 qsig terminal rows.  The output is still an
untrusted oracle result rechecked by `termRowOK`, so soundness does not depend
on proving equivalence with the slower semantic specification.
-/

namespace E19CyclicTerminalOracleFast

open E19Atomic E19AtomicMask

/-- Vertices whose bits occur in a mask, in increasing order. -/
def maskVertices (n u : Nat) : List Nat :=
  (List.range n).filter fun x => u.testBit x

/-- Per-vertex safe colors.  Bit `c` of `safe[x]` means that the cyclic partner
`z=(c-x) mod n` is either `x` or a vertex covered with `x` by a big block.
Because `c=(x+z) mod n`, covered pair `{x,y}` contributes bit `(x+y)%n`. -/
def cyclicSafeMasks (n : Nat) (blocks : List Nat) : Array Nat := Id.run do
  let mut safe := Array.replicate n 0
  for x in List.range n do
    safe := safe.set! x (1 <<< ((2*x) % n))
  for u in blocks do
    let vs := maskVertices n u
    for x in vs do
      for y in vs do
        if x < y then
          let c := (x+y) % n
          safe := safe.set! x ((safe[x]!) ||| (1 <<< c))
          safe := safe.set! y ((safe[y]!) ||| (1 <<< c))
  return safe

/-- Available-color bitmask of one block: intersection of endpoint safe masks. -/
def cyclicFastAvailMask (n : Nat) (safe : Array Nat) (u : Nat) : Nat :=
  (maskVertices n u).foldl (fun a x => a &&& (safe[x]!)) ((1 <<< n) - 1)

/-- One deterministic input-order greedy step using the precomputed safe masks. -/
def cyclicFastGreedyStep (n : Nat) (safe : Array Nat) (u : Nat)
    (assigned : List (Nat × Nat)) : Option Nat :=
  let av := cyclicFastAvailMask n safe u
  match (List.range n).filter (fun c =>
    av.testBit c &&
    assigned.all fun bu => decide ((u &&& bu.1) = 0) || decide (c ≠ bu.2)) with
  | [] => none
  | c :: _ => some c

/-- Input-order greedy assignment, packed five bits per original block index. -/
def cyclicFastGreedyGo (n : Nat) (safe : Array Nat) (idx packed : Nat)
    (assigned : List (Nat × Nat)) : List Nat → Option Nat
  | [] => some packed
  | u :: us =>
    match cyclicFastGreedyStep n safe u assigned with
    | none => none
    | some c =>
      cyclicFastGreedyGo n safe (idx+1) (packed + (c <<< (5*idx))) ((u,c)::assigned) us

/-- Optimized oracle: relabel blocks by `w`, construct safe masks once, then run
the unchanged input-order first-fit greedy assignment. -/
def cyclicFastOracle (n w : Nat) (blocks : List Nat) : Option Nat :=
  let tblocks := blocks.map (applyMaskPos n w)
  let safe := cyclicSafeMasks n tblocks
  cyclicFastGreedyGo n safe 0 0 [] tblocks

/-- Soundness of the optimized oracle.  As before, the oracle output is untrusted
and rechecked by the existing modular certificate checker. -/
theorem cyclicFastOracle_sound {n w : Nat} (hn : 0 < n) {blocks : List Nat}
    (h : (match cyclicFastOracle n w blocks with
          | some packed => termRowOK n w blocks packed
          | none => false) = true) :
    Colored (blocks.toFinset.image (decode n)) := by
  exact E19AtomicMask.termRow_sound_oracle hn (cyclicFastOracle n) h

#print axioms cyclicFastOracle_sound

end E19CyclicTerminalOracleFast
