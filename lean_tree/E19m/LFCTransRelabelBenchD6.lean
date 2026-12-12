import E19m.LFCS13KCatD6
import E19m.LowcliqueForwardScanExecKeyTree
import E19m.LFCS13TKD6C5Data

open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExecKeyTree E19LowcliqueLegalCompute
open E19LowcliqueKeyTree E19LowcliqueForwardEvidence E19LowcliquePackReflection

namespace LFCTransKeyBenchD6Relabel

def scanTrans (parentTargets terminalTargets : KeyTree) (rowP depth : Nat) (parent : List Nat)
    (parentCost cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    actionNegativeEvidenceOK child (costof (popc cand) + parentCost) a payload
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some key => permMaskOK w && decide (((relabelPackedUnsorted w (childOfP rowP cand depth) (depth+1)) &&& 8191) < 8192)
    | none => false
  else false

def consumeTrans (parentTargets terminalTargets : KeyTree)
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := E19BS.get s 4
    let (payload,s2) := E19BS.get s1 (E19LowcliqueForwardScanExec.certPayloadWidth targetBits a)
    if scanTrans parentTargets terminalTargets rowP depth parent cost cand targetBits a payload then
      consumeTrans parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowsTrans (parentTargets terminalTargets : KeyTree)
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let parent := unpackP rowP depth
    let (ok,s1) := consumeTrans parentTargets terminalTargets rowP depth (costL parent) targetBits (legalIndicesC parent (costL parent)) s
    if ok then checkRowsTrans parentTargets terminalTargets depth targetBits rows s1 else (false,s1)

set_option maxHeartbeats 40000000 in
theorem trans_rows_relabel : (checkRowsTrans LFCS13KCatD6.parentTargetsKeyTree LFCS13KCatD6.terminalTargetsKeyTree 6 LFCS13KCatD6.targetBits LFCS13TKD6C5Data.rowPs LFCS13TKD6C5Data.streamRows).1 = true := by
  decide +kernel
#print axioms trans_rows

end LFCTransKeyBenchD6Relabel
