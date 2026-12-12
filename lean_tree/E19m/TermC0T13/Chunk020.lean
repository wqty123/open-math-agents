import E19m.TermC0T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC0T13

theorem terminalChunk020 : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 5186 260) = true := by
  decide +kernel
#print axioms E19TermC0T13.terminalChunk020

end E19TermC0T13
