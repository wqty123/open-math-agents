import E19m.TermC9T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC9T12

theorem terminalChunk021 : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 3626 173) = true := by
  decide +kernel
#print axioms E19TermC9T12.terminalChunk021

end E19TermC9T12
