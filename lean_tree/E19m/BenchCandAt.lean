import E19m.LowcliqueForwardFast2
open E19LowcliqueForwardFast2
namespace BenchCandAt
def rep : Nat → Nat → Nat
 | 0,acc=>acc
 | n+1,acc=>rep n (acc + (candAt (n%2288) &&& 1))
def bench : Nat := rep 10000 0
theorem ok : bench = 5000 := by decide +kernel
end BenchCandAt
