import E19m.TermC13T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC13T13

theorem terminalChunk030 : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 5976 199) = true := by
  decide +kernel
#print axioms E19TermC13T13.terminalChunk030

end E19TermC13T13
