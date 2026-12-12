import E19m.LFCSemD2R0
import E19m.LowcliqueForwardSemanticScanPerm

open E19BS E19Sat E19LowcliqueForwardFast2 E19LowcliqueForwardSemanticScan E19LowcliqueForwardSemanticScanPerm E19LowcliquePermMaskReflection E19LowcliqueLegalCompute E19LowcliqueForwardReflection E19AtomicMask

namespace LFCSemD2IsoCostProf

def isoApplyOnlyOK (w added : Nat) (parent child : List Nat) : Bool :=
  let mapped := (added :: parent).map (applyMaskPosFast 13 w)
  let x := mapped.foldr (fun a acc => acc ^^^ a) 0
  decide (x < 36893488147419103232)

def isoSortOnlyLightOK (w added : Nat) (parent child : List Nat) : Bool :=
  let mapped := (added :: parent).map (applyMaskPosFast 13 w)
  decide ((mapped.insertionSort (· ≤ ·)).length = child.length)

def scanActionProfIso (isoF : Nat → Nat → List Nat → List Nat → Bool)
    (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  if a = 7 ∨ a = 9 then
    let child := (cand :: parent).insertionSort (· ≤ ·)
    let ti := bits payload 0 targetBits
    let w := bits payload targetBits 65
    let targets := if a = 7 then parentTargets else terminalTargets
    wfBlocks child && decide (ti < targets.length) &&
      isoF w cand parent (targets.getD ti [])
  else scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload

def consumeProf (f : List Nat → Nat → Nat → Nat → Nat → Bool)
    (parent : List Nat) (targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true,s)
  | si::sis, s =>
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    if f parent cand targetBits a payload then consumeProf f parent targetBits sis s2 else (false,s2)

def parent0 : List Nat := [7]
def indices0 : List Nat := legalIndicesC parent0 (costL parent0)

set_option maxHeartbeats 40000000 in
theorem prof_iso_apply_only :
    (consumeProf (scanActionProfIso isoApplyOnlyOK LFCSemD2R0.parentTargetsD2 LFCSemD2R0.terminalTargetsD2)
      parent0 3 indices0 LFCSemD2R0.streamRow).1 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
theorem prof_iso_sort_light :
    (consumeProf (scanActionProfIso isoSortOnlyLightOK LFCSemD2R0.parentTargetsD2 LFCSemD2R0.terminalTargetsD2)
      parent0 3 indices0 LFCSemD2R0.streamRow).1 = true := by
  decide +kernel

end LFCSemD2IsoCostProf
