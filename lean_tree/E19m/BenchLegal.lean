import E19m.LowcliqueLegalCompute
import E19m.LowcliqueForwardFast2
open E19LowcliqueLegalCompute E19LowcliqueForwardFast2 E19Sat
namespace BenchLegal
def parent := [7,19,35,67,131,259,515,1027,2051,4099]
def rep : Nat → Nat → Nat
 |0,acc=>acc
 |n+1,acc=>rep n (acc+(legalIndicesC parent 20).length)
def bench:=rep 10 0
theorem ok : bench = 0 := by decide +kernel
end BenchLegal
