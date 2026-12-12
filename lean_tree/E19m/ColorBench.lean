import E19m.LowcliqueForwardFast2
open E19BS E19Atomic E19AtomicMask E19Sat E19LowcliqueForwardFast2
namespace ColorBench
def p0 : Nat := 593825800
def p1 : Nat := 478482440
def p2 : Nat := 574984200
def p3 : Nat := 344297480
def p4 : Nat := 440799240
def p5 : Nat := 325455880
def p6 : Nat := 594059280
def p7 : Nat := 478715920
def p8 : Nat := 556376080
def p9 : Nat := 210346000
def p10 : Nat := 422191120
def p11 : Nat := 191504400
def p12 : Nat := 575451160
def p13 : Nat := 344764440
def p14 : Nat := 556609560
def p15 : Nat := 210579480
def p16 : Nat := 288239640
def p17 : Nat := 172896280
def p18 : Nat := 441499680
def p19 : Nat := 326156320
def q : List Nat := [518,146,6272,1096,4672,2072,1281,2113,392,2338]
def selp (n : Nat) : Nat := (if n % 20 = 0 then p0 else (if n % 20 = 1 then p1 else (if n % 20 = 2 then p2 else (if n % 20 = 3 then p3 else (if n % 20 = 4 then p4 else (if n % 20 = 5 then p5 else (if n % 20 = 6 then p6 else (if n % 20 = 7 then p7 else (if n % 20 = 8 then p8 else (if n % 20 = 9 then p9 else (if n % 20 = 10 then p10 else (if n % 20 = 11 then p11 else (if n % 20 = 12 then p12 else (if n % 20 = 13 then p13 else (if n % 20 = 14 then p14 else (if n % 20 = 15 then p15 else (if n % 20 = 16 then p16 else (if n % 20 = 17 then p17 else (if n % 20 = 18 then p18 else p19)))))))))))))))))))
def unionLane (u c m : Nat) : Nat := u ||| (m <<< (13*c))
def sizeLane (s c m : Nat) : Nat := s + (popc m <<< (6*c))
def classOK (u s c : Nat) : Bool :=
  decide (popc ((u >>> (13*c)) &&& 8191) = ((s >>> (6*c)) &&& 63))
def classesOK (u s : Nat) : Bool :=
  classOK u s 0 && classOK u s 1 && classOK u s 2 && classOK u s 3 && classOK u s 4
def colorAcc (k packed : Nat) : List Nat → Nat → Nat → Nat → Bool
  | [], _, u, s => classesOK u s
  | b::bs, j, u, s =>
    let c := col3 packed j
    if k ≤ c then false
    else colorAcc k packed bs (j+1) (unionLane u c b) (sizeLane s c b)
def colorWitnessFast (q : List Nat) (k packed : Nat) : Bool :=
  decide (k ≤ 5) && colorAcc k packed q 0 0 0
def rep (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n+1, acc => rep f n (acc + f n)
def benchFast : Nat := rep (fun n => if colorWitnessFast q 5 (selp n) then 1 else 0) 1000 0
def benchOld : Nat := rep (fun n => if colorWitnessOK q 5 (selp n) then 1 else 0) 1000 0
theorem okfast : benchFast = 1000 := by decide +kernel
theorem okold : benchOld = 1000 := by decide +kernel
#print axioms okfast
#print axioms okold
end ColorBench
