import E19m.LFCS13TD10C0Data

open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec E19LowcliqueLegalCompute
open E19LowcliqueRowTree E19LowcliqueForwardScanExecTree

namespace LFCTColorBenchD10D

def colorFastGo (k packed : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | b :: bs, i, acc =>
    let c := (packed >>> (3*i)) &&& 7
    if k ≤ c then false
    else if ((b <<< (13*c)) &&& acc) != 0 then false
    else colorFastGo k packed bs (i+1) (acc ||| (b <<< (13*c)))

def colorFastWitness (row : List Nat) (cost payload : Nat) : Bool :=
  let r := min (11 - row.length) ((23 - cost) / 2)
  decide (r < 5) && colorFastGo (5-r) payload row 0 0

def scanColorFast (parentTargets terminalTargets : RowTree) (parent : List Nat) (parentCost : Nat)
    (cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 5 then
    (let cc := parentCost + costof (popc cand); let r := min (11-child.length) ((23-cc)/2); decide (r < 5) && colorWitnessOK child (5-r) payload)
  else if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 then
    negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some target => isoRowFastPermOK w cand parent target
    | none => false
  else false

def consumeColorFast (parentTargets terminalTargets : RowTree)
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanColorFast parentTargets terminalTargets parent cost cand targetBits a payload then
      consumeColorFast parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowsColorFast (parentTargets terminalTargets : RowTree)
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let parent := unpackP rowP depth
    let (ok,s1) := consumeColorFast parentTargets terminalTargets rowP depth (costL parent) targetBits (legalIndicesC parent (costL parent)) s
    if ok then checkRowsColorFast parentTargets terminalTargets depth targetBits rows s1 else (false,s1)

set_option maxHeartbeats 40000000 in
theorem directx_rows : (checkRowsColorFast LFCS13TCatD10.parentTargetsTree LFCS13TCatD10.terminalTargetsTree 10 LFCS13TCatD10.targetBits LFCS13TD10C0Data.rowPs LFCS13TD10C0Data.streamRows).1 = true := by
  decide +kernel
#print axioms directx_rows

end LFCTColorBenchD10D
