import E19m.LowcliqueForwardFastOpt7
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFastOpt7
namespace BitIndicesCostBench
set_option maxHeartbeats 20000000 in
theorem bitindices_len : (legalIndicesFastP 174706346452794268723650567 7 17).length = 211 := by decide +kernel
#print axioms bitindices_len
end BitIndicesCostBench
