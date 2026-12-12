import E19m.LFCSemD2R0
import E19m.LowcliqueForwardSemanticScanFast

open E19BS E19LowcliqueForwardFast2 E19LowcliqueForwardSemanticScan E19LowcliqueForwardSemanticScanFast E19LowcliqueLegalCompute

namespace LFCSemD2ActionProf

def scanActionNoIso (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  if a = 7 ∨ a = 9 then true
  else scanActionSemOK parentTargets terminalTargets parent cand targetBits a payload

def scanActionNoConn (parentTargets terminalTargets : List (List Nat)) (parent : List Nat)
    (cand targetBits a payload : Nat) : Bool :=
  if a = 2 then true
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
theorem prof_noiso :
    (consumeProf (scanActionNoIso LFCSemD2R0.parentTargetsD2 LFCSemD2R0.terminalTargetsD2)
      parent0 3 indices0 LFCSemD2R0.streamRow).1 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
theorem prof_noconn :
    (consumeProf (scanActionNoConn LFCSemD2R0.parentTargetsD2 LFCSemD2R0.terminalTargetsD2)
      parent0 3 indices0 LFCSemD2R0.streamRow).1 = true := by
  decide +kernel

#print axioms prof_noiso
#print axioms prof_noconn
end LFCSemD2ActionProf
