import E19m.LowcliqueForwardScanExecTree

open E19LowcliqueRowTree

namespace LFCS13TCatD2

def parentTargetsTree : RowTree := (.node 8 [7,25,482] (.node 4 [7,25,225] (.node 2 [7,25,98] (.node 1 [7,25,97] (.node 0 [7,25,42] .empty .empty) .empty) (.node 3 [7,25,106] .empty .empty)) (.node 6 [7,25,234] (.node 5 [7,25,226] .empty .empty) (.node 7 [7,25,481] .empty .empty))) (.node 12 [7,57,450] (.node 10 [7,57,202] (.node 9 [7,57,200] .empty .empty) (.node 11 [7,57,449] .empty .empty)) (.node 14 [7,57,458] (.node 13 [7,57,456] .empty .empty) (.node 15 [7,57,961] .empty .empty))))

def terminalTargetsTree : RowTree := .empty

def targetBits : Nat := 5

end LFCS13TCatD2
