import E19m.SplitComputeOpt

namespace E19Split

/-- Experimental carry-sensitive accumulator: bit `13*c+v` is incremented once for every
incidence of a block of colour `c` at vertex `v`.  Any collision causes a carry and hence
strictly reduces the final popcount. -/
def colorAccStep (acc b i packed : Nat) : Nat :=
  let c := colorAt packed i
  if c < 13 then acc + (b <<< (13*c)) else acc + (1 <<< 200)

def colorAccGo : List (Nat × Nat) → Nat → Nat → Nat
  | [], acc, _ => acc
  | bp :: rest, acc, packed => colorAccGo rest (colorAccStep acc bp.1 bp.2 packed) packed

def colorAcc (blocks : List Nat) (packed : Nat) : Nat :=
  colorAccGo blocks.zipIdx 0 packed

def sizeSum : List Nat → Nat
  | [] => 0
  | b::bs => popc13 b + sizeSum bs

def popcGo : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | fuel+1, x, acc => popcGo fuel (x >>> 1) (acc + (x &&& 1))

def popc220 (x : Nat) : Nat := popcGo 220 x 0

def accColorCertificateOK (n : Nat) (blocks : List Nat) (packed : Nat) : Bool :=
  blocksBoundOK n blocks && colorBoundOK blocks packed &&
    decide (popc220 (colorAcc blocks packed) = sizeSum blocks)

end E19Split
