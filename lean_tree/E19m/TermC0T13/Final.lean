import E19m.PackedTerminal
import E19m.TermC0T13.Chunk000
import E19m.TermC0T13.Chunk001
import E19m.TermC0T13.Chunk002
import E19m.TermC0T13.Chunk003
import E19m.TermC0T13.Chunk004
import E19m.TermC0T13.Chunk005
import E19m.TermC0T13.Chunk006
import E19m.TermC0T13.Chunk007
import E19m.TermC0T13.Chunk008
import E19m.TermC0T13.Chunk009
import E19m.TermC0T13.Chunk010
import E19m.TermC0T13.Chunk011
import E19m.TermC0T13.Chunk012
import E19m.TermC0T13.Chunk013
import E19m.TermC0T13.Chunk014
import E19m.TermC0T13.Chunk015
import E19m.TermC0T13.Chunk016
import E19m.TermC0T13.Chunk017
import E19m.TermC0T13.Chunk018
import E19m.TermC0T13.Chunk019
import E19m.TermC0T13.Chunk020
import E19m.TermC0T13.Chunk021
import E19m.TermC0T13.Chunk022
import E19m.TermC0T13.Chunk023
import E19m.TermC0T13.Chunk024
import E19m.TermC0T13.Chunk025
import E19m.TermC0T13.Chunk026
import E19m.TermC0T13.Chunk027
import E19m.TermC0T13.Chunk028
import E19m.TermC0T13.Chunk029
import E19m.TermC0T13.Chunk030
import E19m.TermC0T13.Chunk031

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace E19TermC0T13
open E19PackedTerminal E19Sat E19E2E E19TerminalColoringBridge

def inds000 : List Nat := List.range' 0 259
def inds001 : List Nat := List.range' 259 259
def inds002 : List Nat := List.range' 518 260
def inds003 : List Nat := List.range' 778 259
def inds004 : List Nat := List.range' 1037 259
def inds005 : List Nat := List.range' 1296 260
def inds006 : List Nat := List.range' 1556 259
def inds007 : List Nat := List.range' 1815 259
def inds008 : List Nat := List.range' 2074 260
def inds009 : List Nat := List.range' 2334 259
def inds010 : List Nat := List.range' 2593 259
def inds011 : List Nat := List.range' 2852 260
def inds012 : List Nat := List.range' 3112 259
def inds013 : List Nat := List.range' 3371 259
def inds014 : List Nat := List.range' 3630 260
def inds015 : List Nat := List.range' 3890 259
def inds016 : List Nat := List.range' 4149 259
def inds017 : List Nat := List.range' 4408 260
def inds018 : List Nat := List.range' 4668 259
def inds019 : List Nat := List.range' 4927 259
def inds020 : List Nat := List.range' 5186 260
def inds021 : List Nat := List.range' 5446 259
def inds022 : List Nat := List.range' 5705 259
def inds023 : List Nat := List.range' 5964 260
def inds024 : List Nat := List.range' 6224 259
def inds025 : List Nat := List.range' 6483 259
def inds026 : List Nat := List.range' 6742 260
def inds027 : List Nat := List.range' 7002 259
def inds028 : List Nat := List.range' 7261 259
def inds029 : List Nat := List.range' 7520 260
def inds030 : List Nat := List.range' 7780 259
def inds031 : List Nat := List.range' 8039 260
def allInds : List Nat := (((((((((((((((((((((((((((((((inds000 ++ inds001) ++ inds002) ++ inds003) ++ inds004) ++ inds005) ++ inds006) ++ inds007) ++ inds008) ++ inds009) ++ inds010) ++ inds011) ++ inds012) ++ inds013) ++ inds014) ++ inds015) ++ inds016) ++ inds017) ++ inds018) ++ inds019) ++ inds020) ++ inds021) ++ inds022) ++ inds023) ++ inds024) ++ inds025) ++ inds026) ++ inds027) ++ inds028) ++ inds029) ++ inds030) ++ inds031)

theorem scanAllInds : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At allInds = true := by
  have h0 := terminalChunk000
  have h1 := terminalChunk001
  have h2 := terminalChunk002
  have h3 := terminalChunk003
  have h4 := terminalChunk004
  have h5 := terminalChunk005
  have h6 := terminalChunk006
  have h7 := terminalChunk007
  have h8 := terminalChunk008
  have h9 := terminalChunk009
  have h10 := terminalChunk010
  have h11 := terminalChunk011
  have h12 := terminalChunk012
  have h13 := terminalChunk013
  have h14 := terminalChunk014
  have h15 := terminalChunk015
  have h16 := terminalChunk016
  have h17 := terminalChunk017
  have h18 := terminalChunk018
  have h19 := terminalChunk019
  have h20 := terminalChunk020
  have h21 := terminalChunk021
  have h22 := terminalChunk022
  have h23 := terminalChunk023
  have h24 := terminalChunk024
  have h25 := terminalChunk025
  have h26 := terminalChunk026
  have h27 := terminalChunk027
  have h28 := terminalChunk028
  have h29 := terminalChunk029
  have h30 := terminalChunk030
  have h31 := terminalChunk031
  have c01 := scanTerminalListT1_append h0 h1
  have c02 := scanTerminalListT1_append c01 h2
  have c03 := scanTerminalListT1_append c02 h3
  have c04 := scanTerminalListT1_append c03 h4
  have c05 := scanTerminalListT1_append c04 h5
  have c06 := scanTerminalListT1_append c05 h6
  have c07 := scanTerminalListT1_append c06 h7
  have c08 := scanTerminalListT1_append c07 h8
  have c09 := scanTerminalListT1_append c08 h9
  have c010 := scanTerminalListT1_append c09 h10
  have c011 := scanTerminalListT1_append c010 h11
  have c012 := scanTerminalListT1_append c011 h12
  have c013 := scanTerminalListT1_append c012 h13
  have c014 := scanTerminalListT1_append c013 h14
  have c015 := scanTerminalListT1_append c014 h15
  have c016 := scanTerminalListT1_append c015 h16
  have c017 := scanTerminalListT1_append c016 h17
  have c018 := scanTerminalListT1_append c017 h18
  have c019 := scanTerminalListT1_append c018 h19
  have c020 := scanTerminalListT1_append c019 h20
  have c021 := scanTerminalListT1_append c020 h21
  have c022 := scanTerminalListT1_append c021 h22
  have c023 := scanTerminalListT1_append c022 h23
  have c024 := scanTerminalListT1_append c023 h24
  have c025 := scanTerminalListT1_append c024 h25
  have c026 := scanTerminalListT1_append c025 h26
  have c027 := scanTerminalListT1_append c026 h27
  have c028 := scanTerminalListT1_append c027 h28
  have c029 := scanTerminalListT1_append c028 h29
  have c030 := scanTerminalListT1_append c029 h30
  have c031 := scanTerminalListT1_append c030 h31
  exact c031

theorem indices_cover : allInds = List.range' 0 nodeCount := by
  decide +kernel

theorem scanFull : E19TerminalScan.scanTerminalListT1 target core extOfNode candAt termEntryAt term1At (List.range' 0 nodeCount) = true := by
  rw [← indices_cover]
  exact scanAllInds

#print axioms E19TermC0T13.scanAllInds
#print axioms E19TermC0T13.indices_cover
#print axioms E19TermC0T13.scanFull

end E19TermC0T13
