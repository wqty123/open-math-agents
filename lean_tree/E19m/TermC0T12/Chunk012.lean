import E19m.TermC0T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC0T12

theorem terminalChunk012 : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 1670 139) = true := by
  decide +kernel
#print axioms E19TermC0T12.terminalChunk012

end E19TermC0T12
