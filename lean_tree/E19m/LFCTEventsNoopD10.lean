import E19m.LFCS13TD10Events
open E19BS E19Atomic E19AtomicMask E19Sat
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec E19LowcliqueLegalCompute
open E19LowcliqueRowTree E19LowcliqueForwardScanExecTree
namespace LFCTEventsNoopD10

def consumeEvNoop : List Nat → List Nat → Bool
  | [], [] => true
  | si :: sis, e :: es =>
    if (e &&& 4095) = si then consumeEvNoop sis es else false
  | _, _ => false

def checkEvNoopRows : List Nat → List (List Nat) → Bool
  | [], [] => true
  | rowP :: rowPs, evs :: eventRows =>
    let parent := unpackP rowP 10
    consumeEvNoop (legalIndicesC parent (costL parent)) evs && checkEvNoopRows rowPs eventRows
  | _, _ => false

theorem evnoop : checkEvNoopRows LFCS13TD10Events.rowPs LFCS13TD10Events.eventRows = true := by
  decide +kernel
#print axioms evnoop
end LFCTEventsNoopD10
