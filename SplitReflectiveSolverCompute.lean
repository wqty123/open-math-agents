import SplitCertificateCompute

/-!
Experimental deterministic greedy reflection for support-twelve split certificates.

The solver is an untrusted oracle: it only constructs candidate colors.  Correctness is still
established by rerunning `splitCertificateOK` on the solver output.  Consequently this file contains
computational definitions only and no solver-soundness theorem is needed.  In the current sample100
audit it reconstructed valid certificates for 90 rows; failures are hard rows for this greedy solver,
not unsound outputs.
-/

namespace SplitReflectiveSolver

open SplitCert

def maskBits (n : Nat) : Nat := (1 <<< n) - 1

def clearBits (n mask : Nat) : Nat := maskBits n - (mask &&& maskBits n)

def bitCountUpto (bits m : Nat) : Nat :=
  ((List.range bits).filter fun i => m.testBit i).length

def lowestBitUpto (bits m : Nat) : Nat :=
  ((List.range bits).find? fun i => m.testBit i).getD bits

def highestBitUpto (bits m : Nat) : Nat :=
  ((List.range bits).filter fun i => m.testBit i).foldl (fun _ i => i) 0

/-- Exact color domain of a line under pointwise Low/High splitness. -/
def splitDomain (n line : Nat) : Nat :=
  let mn := lowestBitUpto n line
  let mx := highestBitUpto n line
  ((List.range (mn + 1)).foldl (fun acc c => acc ||| (1 <<< c)) 0) |||
    ((List.range n).filter fun c => mx + 1 ≤ c).foldl (fun acc c => acc ||| (1 <<< c)) 0

structure SolverLine where
  mask : Nat
  dom : Nat
  adj : Nat
  color : Option Nat

def makeAdjacency (lines : List Nat) : List Nat :=
  (List.range lines.length).map fun i =>
    ((List.range lines.length).filter fun j =>
      i ≠ j && ((lines.getD i 0) &&& (lines.getD j 0)) ≠ 0).foldl
      (fun acc j => acc ||| (1 <<< j)) 0

def initialSolverLines (n : Nat) (lines : List Nat) : List SolverLine :=
  let adjs := makeAdjacency lines
  (List.range lines.length).map fun i =>
    let m := lines.getD i 0
    ⟨m, splitDomain n m, adjs.getD i 0, none⟩

def indexedSolverLines (xs : List SolverLine) : List (Nat × SolverLine) :=
  (List.range xs.length).zip xs

def assignedColorMask (xs : List SolverLine) (adj : Nat) : Nat :=
  (indexedSolverLines xs).foldl (fun acc p =>
    if adj.testBit p.1 then
      match p.2.color with
      | some c => acc ||| (1 <<< c)
      | none => acc
    else acc) 0

def availableColors (ncolors : Nat) (dom used : Nat) : Nat :=
  dom &&& clearBits ncolors used

def defaultSolverLine : SolverLine := ⟨0,0,0,none⟩

def forwardOK (ncolors : Nat) (xs : List SolverLine) (i c : Nat) : Bool :=
  if xs.length ≤ i then false else
    let x := xs.getD i defaultSolverLine
    let xi : SolverLine := { x with color := some c }
    let xs' := xs.set i xi
    (indexedSolverLines xs').all fun p =>
      (! xi.adj.testBit p.1) ||
      p.2.color.isSome ||
      decide (availableColors ncolors p.2.dom (assignedColorMask xs' p.2.adj) ≠ 0)

def firstForwardColor (ncolors : Nat) (xs : List SolverLine) (i avail : Nat) : Option Nat :=
  (List.range ncolors).find? fun c =>
    avail.testBit c && forwardOK ncolors xs i c

structure SelectState where
  best : Option Nat
  bestAvail : Nat
  bestCount : Nat
  bestDegree : Nat

def selectMRV (ncolors : Nat) (xs : List SolverLine) : Option (Nat × Nat) :=
  let st : SelectState := (indexedSolverLines xs).foldl (fun st p =>
    match p.2.color with
    | some _ => st
    | none =>
      let av := availableColors ncolors p.2.dom (assignedColorMask xs p.2.adj)
      let cn := bitCountUpto ncolors av
      let deg := bitCountUpto 80 p.2.adj
      match st.best with
      | none => ⟨some p.1, av, cn, deg⟩
      | some _ =>
        if cn < st.bestCount || (cn = st.bestCount && deg > st.bestDegree) then
          ⟨some p.1, av, cn, deg⟩
        else st) ⟨none,0,ncolors+1,0⟩
  match st.best with
  | none => none
  | some i => some (i, st.bestAvail)

partial def greedyGo (ncolors fuel : Nat) (xs : List SolverLine) : Option (List SolverLine) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match selectMRV ncolors xs with
    | none => some xs
    | some (i, avail) =>
      match firstForwardColor ncolors xs i avail with
      | none => none
      | some c =>
        if xs.length ≤ i then none else
          let x := xs.getD i defaultSolverLine
          greedyGo ncolors fuel (xs.set i ({ x with color := some c } : SolverLine))

/-- Run one deterministic no-backtracking greedy MRV solver.  This is a specification of its own
certificate class, not a claim to be bit-for-bit identical to the external C++ scanner: rotation
streams must ultimately be generated or rechecked against this exact Lean solver. -/
def solveGreedy (ncolors : Nat) (lines : List Nat) : Option (List Nat) :=
  let xs0 := initialSolverLines 12 lines
  match greedyGo ncolors (lines.length + 1) xs0 with
  | none => none
  | some xs =>
    if xs.all fun x => x.color.isSome then
      some (xs.map fun x => x.color.getD 0)
    else none

/-- Recompute certificate blocks from the packed row permutation. -/
def certBlocksOfPackedRow (w : Nat) (targetBlocks : List Nat) : List Nat :=
  targetBlocks.map (relabelMaskByPackedPerm w)

/-- Rotation-only greedy row certificate: certificate blocks and colors are recomputed, then the
ordinary split-certificate checker validates the result.  No solver soundness proof is required. -/
def splitGreedyReflectiveRowCertificateOK (w : Nat) (targetBlocks : List Nat) : Bool :=
  let certBlocks := certBlocksOfPackedRow w targetBlocks
  rowPackedPermIdentityOK w targetBlocks certBlocks &&
    match solveGreedy 12 (completionLines 12 certBlocks) with
    | none => false
    | some colors => splitCertificateOK 12 12 certBlocks colors

end SplitReflectiveSolver
