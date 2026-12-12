import E19m.LFCS13MD0C0

open E19BS E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec
open E19Sat E19LowcliqueLegalCompute

namespace LFCScanNoopBench

def consumeNoop (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    consumeNoop rowP depth cost targetBits sis s2

def checkNoop (rowP depth targetBits : Nat) (s : BS) : Bool × BS :=
  let parent := unpackP rowP depth
  consumeNoop rowP depth (costL parent) targetBits (legalIndicesC parent (costL parent)) s

set_option maxHeartbeats 40000000 in
theorem root_noop : (checkNoop 0 0 LFCS13CatD0.targetBits LFCS13MD0C0.streamRows).1 = true := by
  decide +kernel
#print axioms root_noop

end LFCScanNoopBench
