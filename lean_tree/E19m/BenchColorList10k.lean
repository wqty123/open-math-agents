import E19m.LowcliqueForwardReflection
open E19LowcliqueForwardReflection
namespace BenchColorList10k
def row : List Nat := [7, 25, 98, 161, 900, 1036, 2088, 2192, 2306]
def groups : List (List Nat) := [[7, 2088], [25, 98, 900], [161, 1036, 2306], [2192], []]
example : largeRowColorOK 5 row groups = true := by decide +kernel
def rep : Nat -> Bool
| 0 => true
| n+1 => largeRowColorOK 5 row groups && rep n
example : rep 10000 = true := by decide +kernel
#print axioms rep
end BenchColorList10k
