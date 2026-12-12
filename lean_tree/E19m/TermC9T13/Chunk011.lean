import E19m.TermC9T13.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC9T13

theorem terminalChunk011 : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 2575 234) = true := by
  decide +kernel
#print axioms E19TermC9T13.terminalChunk011

end E19TermC9T13
