import E19m.TermC2T12.Data

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC2T12

theorem terminalChunk000 : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 0 114) = true := by
  decide +kernel
#print axioms E19TermC2T12.terminalChunk000

end E19TermC2T12
