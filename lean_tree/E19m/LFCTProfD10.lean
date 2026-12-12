import E19m.LFCS13TD10C0

open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec E19LowcliqueLegalCompute
open E19LowcliqueRowTree E19LowcliqueForwardScanExecTree

namespace LFCTProfD10

def scanNoIso (parentTargets terminalTargets : RowTree) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    wfBlocks child && negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some target => wfBlocks (cand :: parent) && permMaskOK w
    | none => false
  else false

def scanNoNeg (parentTargets terminalTargets : RowTree) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then true
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some target => wfBlocks (cand :: parent) && isoRowFastPermOK w cand parent target
    | none => false
  else false

def consumeProf (f : RowTree → RowTree → List Nat → Nat → Nat → Nat → Nat → Bool)
    (parentTargets terminalTargets : RowTree) (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if f parentTargets terminalTargets parent cand targetBits a payload then
      consumeProf f parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowsProf f (parentTargets terminalTargets : RowTree) (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let parent := unpackP rowP depth
    let (ok,s1) := consumeProf f parentTargets terminalTargets rowP depth (costL parent) targetBits (legalIndicesC parent (costL parent)) s
    if ok then checkRowsProf f parentTargets terminalTargets depth targetBits rows s1 else (false,s1)

set_option maxHeartbeats 40000000 in
theorem noiso : (checkRowsProf scanNoIso LFCS13TCatD10.parentTargetsTree LFCS13TCatD10.terminalTargetsTree 10 LFCS13TCatD10.targetBits LFCS13TD10C0.rowPs LFCS13TD10C0.streamRows).1 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
theorem noneg : (checkRowsProf scanNoNeg LFCS13TCatD10.parentTargetsTree LFCS13TCatD10.terminalTargetsTree 10 LFCS13TCatD10.targetBits LFCS13TD10C0.rowPs LFCS13TD10C0.streamRows).1 = true := by
  decide +kernel

end LFCTProfD10
