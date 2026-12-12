import E19m.LFCS13TD10Events
open E19LowcliqueForwardFast2 E19LowcliqueLegalCompute E19Sat
namespace LFCTLegalOnlyD10
def legalCountRows : List Nat → Nat
 |[]=>0
 |rowP::rows=>
   let parent:=unpackP rowP 10
   (legalIndicesC parent (costL parent)).length + legalCountRows rows
theorem legalcount : legalCountRows LFCS13TD10Events.rowPs = 793 := by decide +kernel
#print axioms legalcount
end LFCTLegalOnlyD10
