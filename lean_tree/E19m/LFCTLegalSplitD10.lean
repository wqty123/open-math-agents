import E19m.LFCS13TD10Events
open E19LowcliqueForwardFast2 E19LowcliqueLegalCompute E19Sat
namespace LFCTLegalSplitD10
def bitsetRows : List Nat → Nat
 |[]=>0
 |rowP::rows=>
   let parent:=unpackP rowP 10
   legalBitsetC parent (costL parent) + bitsetRows rows
theorem bitsets : bitsetRows LFCS13TD10Events.rowPs = 0 := by decide +kernel
def filterRows : List Nat → Nat
 |[]=>0
 |rowP::rows=>
   let parent:=unpackP rowP 10
   ((List.range ncand35).filter fun i => (legalBitsetC parent (costL parent)).testBit i).length + filterRows rows
set_option maxHeartbeats 40000000 in
theorem filters : filterRows LFCS13TD10Events.rowPs = 793 := by decide +kernel
#print axioms filters
end LFCTLegalSplitD10
