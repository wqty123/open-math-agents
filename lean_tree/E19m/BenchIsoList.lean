import E19m.LowcliqueForwardReflection
open E19LowcliqueForwardReflection
namespace BenchIsoList
def w : Nat := 14242959524133701664
def parent : List Nat := [7, 25, 98, 161, 900, 1036, 1168, 2088]
def child : List Nat := [7, 7, 25, 98, 161, 900, 1036, 1168, 2088]
def added : Nat := 7
example : isoRowOK w added parent child = true := by decide +kernel
def rep : Nat -> Bool
| 0 => true
| n+1 => isoRowOK w added parent child && rep n
example : rep 10000 = true := by decide +kernel
#print axioms rep
end BenchIsoList
