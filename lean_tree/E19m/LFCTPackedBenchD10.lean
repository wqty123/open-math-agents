import E19m.LFCS13TD10C0Data

open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec E19LowcliqueLegalCompute
open E19LowcliqueRowTree E19LowcliqueForwardScanExecTree

namespace LFCTPackedBenchD10

def isoRowPlaneOK (w cand rowP : Nat) (target : List Nat) (depth : Nat) : Bool :=
  permMaskOK w &&
    decide (target = sortNats (unpackP (relabelPackedUnsorted w (childOfP rowP cand depth) (depth+1)) (depth+1)))

def scanPlane (parentTargets terminalTargets : RowTree) (rowP depth : Nat) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    wfBlocks child && negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some target => wfBlocks (cand :: parent) && isoRowPlaneOK w cand rowP target depth
    | none => false
  else false

def consumePlane (parentTargets terminalTargets : RowTree)
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanPlane parentTargets terminalTargets rowP depth parent cand targetBits a payload then
      consumePlane parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowsPlane (parentTargets terminalTargets : RowTree)
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let parent := unpackP rowP depth
    let (ok,s1) := consumePlane parentTargets terminalTargets rowP depth (costL parent) targetBits (legalIndicesC parent (costL parent)) s
    if ok then checkRowsPlane parentTargets terminalTargets depth targetBits rows s1 else (false,s1)

set_option maxHeartbeats 40000000 in
theorem plane_rows : (checkRowsPlane LFCS13TCatD10.parentTargetsTree LFCS13TCatD10.terminalTargetsTree 10 LFCS13TCatD10.targetBits LFCS13TD10C0Data.rowPs LFCS13TD10C0Data.streamRows).1 = true := by
  decide +kernel
#print axioms plane_rows

end LFCTPackedBenchD10
