import E19m.LFCS13MD10C0

open E19BS E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec
open E19Sat E19LowcliqueLegalCompute

namespace LFCScanNoopBench10

def consumeNoop (rowP depth cost targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | si :: sis, s =>
    let cand := candAt si
    let (a,s1) := get s 4
    let (payload,s2) := get s1 (certPayloadWidth targetBits a)
    consumeNoop rowP depth cost targetBits sis s2

def checkRowsNoop (depth targetBits : Nat) : List Nat → BS → Bool × BS
  | [], s => (true, s)
  | rowP :: rows, s =>
    let parent := unpackP rowP depth
    let (ok,s1) := consumeNoop rowP depth (costL parent) targetBits (legalIndicesC parent (costL parent)) s
    if ok then checkRowsNoop depth targetBits rows s1 else (false,s1)

set_option maxHeartbeats 40000000 in
theorem rows_noop : (checkRowsNoop 10 LFCS13CatD10.targetBits LFCS13MD10C0.rowPs LFCS13MD10C0.streamRows).1 = true := by
  decide +kernel
#print axioms rows_noop

end LFCScanNoopBench10
