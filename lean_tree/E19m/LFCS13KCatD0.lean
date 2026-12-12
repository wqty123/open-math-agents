import E19m.LowcliqueKeyTree

set_option maxHeartbeats 20000000
set_option maxRecDepth 1000000

open E19LowcliqueKeyTree

namespace LFCS13KCatD0

def parentTargetsKeyTree : KeyTree := (.node 1 15 (.node 0 7 .empty .empty) (.node 2 31 .empty .empty))

def terminalTargetsKeyTree : KeyTree := .empty

def targetBits : Nat := 2

end LFCS13KCatD0
