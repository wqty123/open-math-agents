import E19m.LowcliqueLegalCompute
import E19m.LowcliquePermMaskReflection
import Mathlib.Data.List.Sort
import E19m.LowcliqueChildEvidence

/-!
Computation-only executable copy of the semantic lowclique scan validator.

This module intentionally avoids the heavy semantic/reflection import chain.  The
boolean executables are textual copies of the already reflected validators; a separate
semantic adapter imports both versions and uses definitional equality to transfer chunk
acceptance without re-evaluating certificate data.
-/

open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueLegalCompute E19LowcliquePermMaskReflection E19LowcliqueForwardEvidence

namespace E19LowcliqueForwardScanExec

/-- Local copy of mathlib insertion sort, kept dependency-free for computation chunks. -/
def orderedInsertR (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: orderedInsertR a l

def insertionSortR (l : List Nat) : List Nat :=
  l.foldr orderedInsertR []

/-- Number of row masks containing vertex bit `v`. -/
def incidenceCount (row : List Nat) (v : Nat) : Nat :=
  (row.filter fun m => m.testBit v).length

/-- Explicit replication-cap breach witness: more than five row blocks contain bit `v`. -/
def repBreachOK (row : List Nat) (v : Nat) : Bool :=
  decide (v < 13) && decide (5 < incidenceCount row v)

/-- Number of other row masks intersecting mask `m`. -/
def degreeCount (row : List Nat) (m : Nat) : Nat :=
  (row.filter fun x => decide (x ≠ m) && ((m &&& x) != 0)).length

/-- Explicit low-degree witness, with the block identified by row index. -/
def degBreachOK (row : List Nat) (cost i : Nat) : Bool :=
  let r := min (11 - row.length) ((23 - cost) / 2)
  decide (i < row.length) &&
    decide (degreeCount row (row.getD i 0) + r < 5)

/-- Explicit disconnection witness. -/
def connBreachOK (row inside : List Nat) : Bool :=
  decide (inside ≠ []) &&
  inside.all (fun a => decide (a ∈ row)) &&
  row.any (fun b => !inside.contains b) &&
  inside.all (fun a => row.all fun b =>
    inside.contains b || ((a &&& b) == 0))

/-- Explicit pairwise-intersecting six-block witness. -/
def k6BreachOK (row bs : List Nat) : Bool :=
  decide (bs.length = 6) &&
  decide bs.Nodup &&
  bs.all (fun a => decide (a ∈ row)) &&
  bs.all (fun a => bs.all fun b => (a == b) || ((a &&& b) != 0))

/-- Positive large-block intersection-coloring witness. -/
def largeRowColorOK (k : Nat) (blocks : List Nat) (groups : List (List Nat)) : Bool :=
  blocks.all (· < 2^13) &&
  decide (groups.length ≤ k) &&
  groups.all (fun g => g.all fun a => g.all fun b => a == b || (a &&& b) == 0) &&
  blocks.all (fun a => groups.any fun g => g.contains a)

/-- Explicit positive low-color witness at the chromatic-horizon bound. -/
def lowColorBreachOK (row : List Nat) (cost : Nat) (groups : List (List Nat)) : Bool :=
  let r := min (11 - row.length) ((23 - cost) / 2)
  decide (r < 5) && largeRowColorOK (5 - r) row groups

/-- Positive row-isomorphism witness. -/
def isoRowOK (w added : Nat) (parent child : List Nat) : Bool :=
  permOK 13 w &&
  decide (child = ((added :: parent).map (applyMaskPos 13 w)).insertionSort (· ≤ ·))

/-- Fast-permutation positive row-isomorphism witness. -/
def isoRowFastPermOK (w added : Nat) (parent child : List Nat) : Bool :=
  permMaskOK w &&
    decide (child = ((added :: parent).map (applyMaskPosFast 13 w)).insertionSort (· ≤ ·))

def certPayloadWidth (targetBits a : Nat) : Nat :=
  if a = 0 ∨ a = 4 then 4
  else if a = 1 then 24
  else if a = 2 then 11
  else if a = 5 then 33
  else if a = 7 ∨ a = 9 then targetBits + 65
  else 0

def masksAtIndices (row : List Nat) (ixs : List Nat) : List Nat :=
  ixs.map fun i => row.getD i 0

def masksAtSplit (row : List Nat) (split : Nat) : List Nat :=
  (row.zipIdx.filter fun bi => split.testBit bi.2).map Prod.fst

def colorGroupsOfPacking (row : List Nat) (k packed : Nat) : List (List Nat) :=
  (List.range k).map fun c =>
    (row.zipIdx.filter fun bi => col3 packed bi.2 = c).map Prod.fst

/-- Decode one compressed negative witness. -/
def decodeNegativeEvidence (child : List Nat) (a payload : Nat) : ChildEvidence :=
  if a = 0 then .rep payload
  else if a = 1 then .k6 (masksAtIndices child (idxs6 payload))
  else if a = 2 then .conn (masksAtSplit child payload)
  else if a = 4 then .degree payload
  else if a = 5 then
    let cost := costL child
    let r := min (11 - child.length) ((23 - cost) / 2)
    .lowColor (colorGroupsOfPacking child (5 - r) payload)
  else .rep 0

/-- Validate decoded negative evidence directly against the sorted child row. -/
def negativeEvidenceOKRow (child : List Nat) : ChildEvidence → Bool
  | .rep v => repBreachOK child v
  | .k6 bs => k6BreachOK child bs
  | .conn inside => connBreachOK child inside
  | .degree i => degBreachOK child (costL child) i
  | .lowColor groups => lowColorBreachOK child (costL child) groups
  | .iso _ => false

/-- Validate one scan action with fast permutation checking. -/
def scanActionPermOK (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    wfBlocks child &&
      negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    wfBlocks (cand :: parent) && decide (ti < targets.length) &&
      isoRowFastPermOK w cand parent (targets.getD ti [])
  else false

def consumeCertScanPerm (parentTargets terminalTargets : List (List Nat))
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionPermOK parentTargets terminalTargets parent cand targetBits a payload then
      consumeCertScanPerm parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowCertPermR (parentTargets terminalTargets : List (List Nat))
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeCertScanPerm parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s

/-- Validate a concatenated sequence of same-depth row scans. -/
def checkRowsCertPermR (parentTargets terminalTargets : List (List Nat))
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let (ok,s1) := checkRowCertPermR parentTargets terminalTargets rowP depth targetBits s
    if ok then checkRowsCertPermR parentTargets terminalTargets depth targetBits rows s1
    else (false, s1)

end E19LowcliqueForwardScanExec
