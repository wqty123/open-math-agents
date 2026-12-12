import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace TransVarBench
def w0 : Nat := 14242959524133701664
def w1 : Nat := 445092485129178177
def w2 : Nat := 1166830644767133794
def w3 : Nat := 2342306466862666883
def w4 : Nat := 3531961590909999268
def w5 : Nat := 4722059818143325381
def w6 : Nat := 5912171892351213798
def w7 : Nat := 7102284399277057287
def w8 : Nat := 8292396919725336872
def w9 : Nat := 9482509440596192585
def w10 : Nat := 10672621961480253802
def w11 : Nat := 11862734482364727691
def w12 : Nat := 13052847003249214476
def row : Nat := 1163581660554582127016549557435729409
def selw (n : Nat) : Nat := (if n % 13 = 0 then w0 else (if n % 13 = 1 then w1 else (if n % 13 = 2 then w2 else (if n % 13 = 3 then w3 else (if n % 13 = 4 then w4 else (if n % 13 = 5 then w5 else (if n % 13 = 6 then w6 else (if n % 13 = 7 then w7 else (if n % 13 = 8 then w8 else (if n % 13 = 9 then w9 else (if n % 13 = 10 then w10 else (if n % 13 = 11 then w11 else w12))))))))))))
def rep : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => rep n (acc + ((transKeyP (selw n) row 10) &&& 1))
def bench : Nat := rep 1000 0
theorem ok : bench = 231 := by decide +kernel
#print axioms ok
end TransVarBench
