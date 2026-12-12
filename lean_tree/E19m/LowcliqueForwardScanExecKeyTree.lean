import E19m.LowcliqueForwardScanExec
import E19m.LowcliqueKeyTree

/-!
Computation-only scan validator using logarithmic row-tree lookup.

This is intended for production chunks.  It keeps all small-row evidence validation identical
to `LowcliqueForwardScanExec`, but replaces linear target-list indexing by an index-keyed
binary tree lookup.
-/

open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec E19LowcliqueLegalCompute
open E19LowcliqueKeyTree E19LowcliqueForwardEvidence E19LowcliquePackReflection

namespace E19LowcliqueForwardScanExecKeyTree

/-- Validate negative scan evidence; chromatic-horizon witnesses use the direct
packed positive coloring checker instead of materializing color groups.  The cost is
supplied incrementally by the caller. -/
def actionNegativeEvidenceOK (child : List Nat) (cost a payload : Nat) : Bool :=
  if a = 5 then
    E19LowcliqueForwardFast2.lowColorDirectWitnessOK child cost payload
  else if a = 4 then
    degBreachOK child cost payload
  else
    negativeEvidenceOKRow child (decodeNegativeEvidence child a payload)

def scanActionPermKeyTreeOK (parentTargets terminalTargets : KeyTree) (parent : List Nat)
    (parentCost cand targetBits a payload : Nat) : Bool :=
  let child := (cand :: parent).insertionSort (· ≤ ·)
  if a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 5 then
    actionNegativeEvidenceOK child (costof (popc cand) + parentCost) a payload
  else if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    match lookup targets ti with
    | some key => isoRowKeyFastPermOK w cand parent key
    | none => false
  else false

def consumeCertScanPermKeyTree (parentTargets terminalTargets : KeyTree)
    (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let parent := unpackP rowP depth
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionPermKeyTreeOK parentTargets terminalTargets parent cost cand targetBits a payload then
      consumeCertScanPermKeyTree parentTargets terminalTargets rowP depth cost targetBits sis s2
    else (false, s2)

def checkRowCertPermKeyTreeR (parentTargets terminalTargets : KeyTree)
    (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeCertScanPermKeyTree parentTargets terminalTargets rowP depth (costL parent) targetBits
    (legalIndicesC parent (costL parent)) s

def checkRowsCertPermKeyTreeR (parentTargets terminalTargets : KeyTree)
    (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let (ok,s1) := checkRowCertPermKeyTreeR parentTargets terminalTargets rowP depth targetBits s
    if ok then checkRowsCertPermKeyTreeR parentTargets terminalTargets depth targetBits rows s1
    else (false, s1)

end E19LowcliqueForwardScanExecKeyTree
