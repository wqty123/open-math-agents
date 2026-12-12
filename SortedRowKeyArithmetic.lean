import E19m.ScanOrderEnumeration

namespace E19SortedRowKeyArithmetic

def rowKeyBase : Nat := 8192

def sortedRowKey (rows : List Nat) : Nat :=
  rows.length * rowKeyBase ^ 11 +
    (rows.foldl (fun acc row => acc * rowKeyBase + row) 0) *
      rowKeyBase ^ (11 - rows.length)

theorem sortedRowKey_micro3158 :
    sortedRowKey [7, 56, 193, 330, 769, 1033] =
      66911772810376948522380040170574591681363968 := by
  decide +kernel

theorem sortedRowKey_micro3158_child :
    sortedRowKey [7, 56, 193, 330, 652, 769, 1033] =
      78062145409642260057777083854518365504667648 := by
  decide +kernel

#print axioms sortedRowKey_micro3158

end E19SortedRowKeyArithmetic
