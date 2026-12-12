import E19m.TermC9T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC9T12

theorem terminalChunk006 : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 1036 172) = true := by
  decide +kernel
#print axioms E19TermC9T12.terminalChunk006

end E19TermC9T12
