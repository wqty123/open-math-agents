import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace EnumBitsCostBench
set_option maxHeartbeats 20000000 in
theorem enumbits_len : (legalIndicesFastP 174706346452794268723650567 7 17).length = 211 := by decide +kernel
#print axioms enumbits_len
end EnumBitsCostBench
