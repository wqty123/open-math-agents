import E19m.PackedTerminal
import E19m.TermC14T13.Chunk000

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC14T13
open E19PackedTerminal E19Sat E19E2E E19TerminalColoringBridge

def inds000 : List Nat := List.range' 0 40
def allInds : List Nat := inds000

theorem scanAllInds : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At allInds = true := by
  have h0 := terminalChunk000
  exact h0

theorem indices_cover : allInds = List.range' 0 nodeCount := by
  decide +kernel

theorem scanFull : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 0 nodeCount) = true := by
  rw [← indices_cover]
  exact scanAllInds

#print axioms E19TermC14T13.scanAllInds
#print axioms E19TermC14T13.indices_cover
#print axioms E19TermC14T13.scanFull

end E19TermC14T13
