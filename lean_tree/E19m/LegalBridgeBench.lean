import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace LegalBridgeBench
def row : List Nat := [7,25,42,52,76,449,578]
def rowP : Nat := 174706346452794268723650567
def cost : Nat := 17
set_option maxHeartbeats 20000000 in
theorem legal_fast_eq_slow :
    (legalIndicesFastP rowP 7 cost).map candAt = candList row := by
  decide +kernel
#print axioms legal_fast_eq_slow
end LegalBridgeBench
