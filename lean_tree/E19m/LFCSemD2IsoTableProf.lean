import E19m.LFCSemD2R0
import E19m.LowcliqueForwardSemanticScanPerm
import E19m.LowcliquePosTableBench

open E19BS E19Sat E19LowcliqueForwardFast2 E19LowcliqueForwardSemanticScan E19LowcliqueForwardSemanticScanPerm E19LowcliqueLegalCompute E19LowcliqueForwardReflection E19AtomicMask E19LowcliquePosTable E19LowcliqueCandidateTableCert

namespace LFCSemD2IsoTableProf

def relabelByTable (w b : Nat) : Nat :=
  applyMaskPosTable w (posPackedAt (candInvAt b))

def isoRowTableOK (w si added : Nat) (parent child : List Nat) : Bool :=
  permMaskOK w &&
    decide (child = ((applyMaskPosTable w (posPackedAt si)) :: parent.map (relabelByTable w)).insertionSort (· ≤ ·))

def scanActionTableIso (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (si cand targetBits a payload : Nat) : Bool :=
  if a = 7 ∨ a = 9 then
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    wfBlocks (cand :: parent) && decide (ti < targets.length) &&
      isoRowTableOK w si cand parent (targets.getD ti [])
  else scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload

def consumeProf (parent : List Nat) (targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true,s)
  | si::sis, s =>
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if scanActionTableIso LFCSemD2R0.parentTargetsD2 LFCSemD2R0.terminalTargetsD2 parent si cand targetBits a payload then consumeProf parent targetBits sis s2 else (false,s2)

def parent0 : List Nat := [7]
def indices0 : List Nat := legalIndicesC parent0 (costL parent0)

set_option maxHeartbeats 40000000 in
theorem prof_iso_table :
    (consumeProf parent0 3 indices0 LFCSemD2R0.streamRow).1 = true := by
  decide +kernel

end LFCSemD2IsoTableProf
