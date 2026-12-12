import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace OpBench
def rep (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => rep f n (acc ^^^ f n)
def w : Nat := 14242959524133701664
def row : Nat := 1163581660554582127016549557435729409
def bench : Nat := rep (fun _ => if permMaskOK w then transKeyP w row 10 else 0) 1000 0
theorem ok : bench = 0 := by decide +kernel
#print axioms ok
end OpBench
