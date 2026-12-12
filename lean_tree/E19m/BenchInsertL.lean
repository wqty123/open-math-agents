import E19m.LowcliqueForwardFast2
import E19m.LowcliqueForwardScanExec
open E19LowcliqueForwardFast2 E19LowcliqueForwardScanExec
namespace BenchInsertL
def parent := [7,19,35,67,131,259,515,1027,2051,4099]
def rowP := packL parent
def repList : Nat → Nat → Nat
 | 0,acc=>acc
 | n+1,acc=>repList n (acc + (((((n%7000)+7) :: parent).insertionSort (· ≤ ·)).length))
def repPack : Nat → Nat → Nat
 | 0,acc=>acc
 | n+1,acc=>repPack n (acc + (unpackP (childOfP rowP ((n%7000)+7) 10) 11).length)
def benchl:=repList 1000 0
def benchp:=repPack 1000 0
theorem okl : benchl = 11000 := by decide +kernel
theorem okp : benchp = 11000 := by native_decide
end BenchInsert
