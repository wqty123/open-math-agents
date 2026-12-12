import E19m.LowcliqueForwardScanExecTree

open E19LowcliqueRowTree

namespace LFCS13TCatD1

def parentTargetsTree : RowTree := (.node 2 [7,121] (.node 1 [7,57] (.node 0 [7,25] .empty .empty) .empty) (.node 4 [15,241] (.node 3 [15,113] .empty .empty) .empty))

def terminalTargetsTree : RowTree := .empty

def targetBits : Nat := 3

end LFCS13TCatD1
