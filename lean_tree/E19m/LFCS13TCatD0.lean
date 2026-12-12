import E19m.LowcliqueForwardScanExecTree

open E19LowcliqueRowTree

namespace LFCS13TCatD0

def parentTargetsTree : RowTree := (.node 1 [15] (.node 0 [7] .empty .empty) (.node 2 [31] .empty .empty))

def terminalTargetsTree : RowTree := .empty

def targetBits : Nat := 2

end LFCS13TCatD0
