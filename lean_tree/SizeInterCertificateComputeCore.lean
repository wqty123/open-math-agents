import E19m.TerminalCompute
import MaskValidComputeCore
import SizeInterMaskComputeCore

/-!
Pure executable scan-certificate checkers.  This file deliberately avoids semantic
imports; heavy soundness proofs live in `SizeInterSatInterface`.
-/

open E19Atomic E19AtomicMask E19Sat
open MaskValidReflect SizeInterMaskCompute

namespace SizeInterSat

/-- One scan-aware certificate node check.  `quickScan` sees the current block masks
and a candidate `(mask, cost)`.  Only passing candidates need witnesses. -/
def checkNodeScan (candL perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickScan bs bc then
      match ws with
      | w :: ws' => attemptOK [] candL perms mem bs bc.1 w &&
          checkNodeScan candL perms mem bs quickScan cs ws'
      | [] => false
    else checkNodeScan candL perms mem bs quickScan cs ws

/-- All catalog nodes are well-formed and scan-closed. -/
def satOKScan (candL : List Nat) (candC : List (Nat × Nat)) (perms : List Nat) (mem : List Nat → Bool)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    let bs := blocksOf [] candL nw.1
    wfBlocks bs && checkNodeScan candL perms mem bs quickScan candC nw.2


def checkNodeScanLocal (candL perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickScan bs bc then
      match ws with
      | w :: ws' => attemptOK [] candL perms mem bs bc.1 w &&
          checkNodeScanLocal candL perms mem bs quickScan cs ws'
      | [] => false
    else checkNodeScanLocal candL perms mem bs quickScan cs ws

def satOKScanLocal (candL perms : List Nat) (mem : List Nat → Bool)
    (quickScan : List Nat → (Nat × Nat) → Bool)
    (nodes : List (List Nat × List (Nat × Nat) × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    let bs := blocksOf [] candL nw.1
    validBlocksBits bs && checkNodeScanLocal candL perms mem bs quickScan nw.2.1 nw.2.2


def scanPassingCandidates (candC : List (Nat × Nat)) (bs : List Nat) : List (Nat × Nat) :=
  candC.filter (quickScanMask bs)

def satOKScanComputed (candL : List Nat) (candC : List (Nat × Nat)) (perms : List Nat)
    (mem : List Nat → Bool)
    (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    let bs := blocksOf [] candL nw.1
    validBlocksBits bs &&
      checkNodeScanLocal candL perms mem bs quickScanMask
        (scanPassingCandidates candC bs) nw.2



/-- Cost/size/legality part of the exact mask scan, excluding the expensive
size/intersection maximality arithmetic. -/
def legalBasicScanMask (bs : List Nat) (bc : Nat × Nat) : Bool :=
  let b := bc.1
  decide (b < 8192) &&
  decide (3 ≤ popc b) &&
  decide (popc b ≤ 5) &&
  decide (bc.2 = costof (popc b)) &&
  (!bs.contains b) &&
  bs.all (fun u => clear (b &&& u) == 0) &&
  decide (costL bs + bc.2 ≤ 23)

/-- Exact legal candidates of a node. -/
def legalScanCandidates (candC : List (Nat × Nat)) (bs : List Nat) : List (Nat × Nat) :=
  candC.filter (legalBasicScanMask bs)

/-- Pass-only scan predicate for candidates already verified legal. -/
def passOnlyScanMask (bs : List Nat) (bc : Nat × Nat) : Bool :=
  passSizeInterMask bs bc.1

def passScanningCandidates (legal : List (Nat × Nat)) (bs : List Nat) : List (Nat × Nat) :=
  legal.filter (passOnlyScanMask bs)

/-- Scalar certificate format with an exactness-checked legal-candidate oracle.
The kernel verifies that the node-local list is exactly the legal-candidate list,
then evaluates the expensive pass arithmetic only on those legal candidates. -/
def satOKScanLegalComputed (candL : List Nat) (candC : List (Nat × Nat)) (perms : List Nat)
    (mem : List Nat → Bool)
    (nodes : List (List Nat × List (Nat × Nat) × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    let bs := blocksOf [] candL nw.1
    validBlocksBits bs &&
      decide (nw.2.1 = legalScanCandidates candC bs) &&
      checkNodeScanLocal candL perms mem bs passOnlyScanMask
        (passScanningCandidates nw.2.1 bs) nw.2.2


/-- Mask-direct witness validation.  This avoids the very expensive candidate-index
`getD` lookups used by the compressed index representation. -/
def attemptOKMasks (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) (b : Nat)
    (wt : Nat × List Nat) : Bool :=
  decide (wt.1 < perms.length) && mem wt.2 &&
    setEqB ((b :: bs).map (applyMaskPos 13 (perms.getD wt.1 0))) wt.2

def checkNodeScanMasks (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], _ => true
  | bc :: cs, ws =>
    if quickScan bs bc then
      match ws with
      | w :: ws' => attemptOKMasks perms mem bs bc.1 w &&
          checkNodeScanMasks perms mem bs quickScan cs ws'
      | [] => false
    else checkNodeScanMasks perms mem bs quickScan cs ws

/-- Mask-direct scalar certificate with exactness-checked legal candidates. -/
def satOKScanLegalMasksComputed (candC : List (Nat × Nat)) (perms : List Nat)
    (mem : List Nat → Bool)
    (nodes : List (List Nat × List (Nat × Nat) × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    let bs := nw.1
    validBlocksBits bs &&
      decide (nw.2.1 = legalScanCandidates candC bs) &&
      checkNodeScanMasks perms mem bs passOnlyScanMask
        (passScanningCandidates nw.2.1 bs) nw.2.2

/-- Local terminal-row predicate: a raw insertion child whose cost already exceeds
the internal-extension budget.  Purely local — no stream membership needed. -/
def terminalRowOK (bs : List Nat) : Bool :=
  validBlocksBits bs && decide (22 ≤ costL bs)

/-- Fixed-order scan-stream checker.  Iterates the full candidate list in order;
for every passing candidate it either consumes one stored internal witness
`(permIndex, childRows)` (when the child cost stays ≤ 21) or derives the terminal
child `b :: bs` locally and validates `terminalRowOK` — terminal edges store
nothing.  The witness list must be consumed exactly. -/
def checkNodeScanStream (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List (Nat × List Nat) → Bool
  | [], ws => ws.isEmpty
  | bc :: cs, ws =>
    if quickScan bs bc then
      if costL bs + bc.2 ≤ 21 then
        match ws with
        | w :: ws' => attemptOKMasks perms mem bs bc.1 w &&
            checkNodeScanStream perms mem bs quickScan cs ws'
        | [] => false
      else terminalRowOK (bc.1 :: bs) &&
        checkNodeScanStream perms mem bs quickScan cs ws
    else checkNodeScanStream perms mem bs quickScan cs ws

/-- Stream-format parent checker: `nodes` carries only internal rows plus their
ordered internal-edge witness lists. -/
def satOKScanStream (candC : List (Nat × Nat)) (perms : List Nat)
    (mem : List Nat → Bool)
    (nodes : List (List Nat × List (Nat × List Nat))) : Bool :=
  nodes.all fun nw =>
    validBlocksBits nw.1 &&
      checkNodeScanStream perms mem nw.1 quickScanMask candC nw.2

/-! ### v2: derived children — witnesses are permutation indices only

Verified externally on all 2,455,025 internal edges (bad0): the canonical child
row list is exactly the sorted permutation-image of the raw insertion rows, so
`childRows` never needs to be stored.  Definition edges always use the identity
permutation, but the format stays uniform. -/

/-- Insertion into a sorted mask list.  Local implementation keeps this module
dependency-pure for kernel shard reuse. -/
def insertSortedNat : Nat → List Nat → List Nat
  | a, [] => [a]
  | a, b :: l => if a ≤ b then a :: b :: l else b :: insertSortedNat a l

/-- Canonical ascending sort of a mask list. -/
def sortNatList : List Nat → List Nat
  | [] => []
  | a :: l => insertSortedNat a (sortNatList l)

/-- Canonical child rows derived from the insertion and a vertex permutation. -/
def deriveChildRows (perms : List Nat) (bs : List Nat) (b : Nat) (pid : Nat) : List Nat :=
  sortNatList ((b :: bs).map (applyMaskPos 13 (perms.getD pid 0)))

/-- v2 witness validation: the witness is only a permutation index. -/
def attemptOKDerived (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat) (b : Nat)
    (pid : Nat) : Bool :=
  decide (pid < perms.length) && mem (deriveChildRows perms bs b pid)

/-- v2 fixed-order stream checker: the witness stream is a plain list of
permutation indices, consumed in candidate order for internal passers only. -/
def checkNodeScanStream2 (perms : List Nat) (mem : List Nat → Bool) (bs : List Nat)
    (quickScan : List Nat → (Nat × Nat) → Bool) :
    List (Nat × Nat) → List Nat → Bool
  | [], ws => ws.isEmpty
  | bc :: cs, ws =>
    if quickScan bs bc then
      if costL bs + bc.2 ≤ 21 then
        match ws with
        | w :: ws' => attemptOKDerived perms mem bs bc.1 w &&
            checkNodeScanStream2 perms mem bs quickScan cs ws'
        | [] => false
      else terminalRowOK (bc.1 :: bs) &&
        checkNodeScanStream2 perms mem bs quickScan cs ws
    else checkNodeScanStream2 perms mem bs quickScan cs ws

/-- v2 stream-format parent checker: nodes carry only internal rows plus ordered
permutation-index streams. -/
def satOKScanStream2 (candC : List (Nat × Nat)) (perms : List Nat)
    (mem : List Nat → Bool)
    (nodes : List (List Nat × List Nat)) : Bool :=
  nodes.all fun nw =>
    validBlocksBits nw.1 &&
      checkNodeScanStream2 perms mem nw.1 quickScanMask candC nw.2

end SizeInterSat
