import E19m.LowcliqueKeyTree

set_option maxHeartbeats 20000000
set_option maxRecDepth 1000000

open E19LowcliqueKeyTree

namespace LFCS13KCatD1

def parentTargetsKeyTree : KeyTree := (.node 2 991239 (.node 1 466951 (.node 0 204807 .empty .empty) .empty) (.node 4 1974287 (.node 3 925711 .empty .empty) .empty))

def terminalTargetsKeyTree : KeyTree := .empty

def targetBits : Nat := 3

end LFCS13KCatD1
