import E19m.LFCS13KCatD6
import E19m.LowcliqueForwardScanExecKeyTree
import E19m.LFCS13TKD6C5Data

open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec E19LowcliqueForwardScanExecKeyTree E19LowcliqueLegalCompute
open E19LowcliqueKeyTree E19LowcliqueForwardEvidence E19LowcliquePackReflection

namespace LFCDegFastBenchD6

def degreeCountLight : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, m => (if x ≠ m && (m &&& x) != 0 then 1 else 0) + degreeCountLight xs m

def degBreachLightOK (row : List Nat) (cost i : Nat) : Bool :=
  let r := min (11 - row.length) ((23 - cost) / 2)
  decide (i < row.length) &&
    decide (degreeCountLight row (row.getD i 0) + r < 5)

def actionNegativeLightOK (child : List Nat) (cost a payload : Nat) : Bool :=
  if a = 5 then
    E19LowcliqueForwardFast2.lowColorDirectWitnessOK child cost payload
  else if a = 4 then
    degBreachLightOK child cost payload
  else
    negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)

def scanLight (parentTargets terminalTargets : KeyTree) (parent : List Nat)
    (parentCost cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    actionNegativeLightOK child (costof (popc cand) + parentCost) a payload
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some key => isoRowKeyFastPermOK w cand parent key
    | none => false
  else false

def consumeLight (parentTargets terminalTargets : KeyTree)
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := E19BS.get s 4
    let (payload,s2) := E19BS.get s1 (E19LowcliqueForwardScanExec.certPayloadWidth targetBits a)
    if scanLight parentTargets terminalTargets parent cost cand targetBits a payload then
      consumeLight parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowsLight (parentTargets terminalTargets : KeyTree)
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let parent := unpackP rowP depth
    let (ok,s1) := consumeLight parentTargets terminalTargets rowP depth (costL parent) targetBits (legalIndicesC parent (costL parent)) s
    if ok then checkRowsLight parentTargets terminalTargets depth targetBits rows s1 else (false,s1)

set_option maxHeartbeats 40000000 in
theorem light_rows : (checkRowsLight LFCS13KCatD6.parentTargetsKeyTree LFCS13KCatD6.terminalTargetsKeyTree 6 LFCS13KCatD6.targetBits LFCS13TKD6C5Data.rowPs LFCS13TKD6C5Data.streamRows).1 = true := by
  decide +kernel
#print axioms light_rows

end LFCDegFastBenchD6
