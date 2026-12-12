import Init

/-!
Computation-only internal-factorization row-certificate checker.

Certificate format:
* `row` is the sorted list of large-block 13-bit masks.
* `edgeColors` packs the upper triangle of a 13×13 nibble matrix; the color of
  `x < y` is lane `13*x+y`.
* `largeColors` packs one nibble per row block, in row order.
-/


namespace E19InternalFactorizationCompute

def bits (x pos len : Nat) : Nat := (x >>> pos) &&& ((1 <<< len) - 1)

/-- Color of the unordered pair `x,y`, stored in the upper triangle of a 13×13
nibble matrix.  Matrix format avoids all pair-index arithmetic in the semantic bridge. -/
def edgeColor (edgeColors x y : Nat) : Nat :=
  if x < y then bits edgeColors (4*(13*x+y)) 4
  else if y < x then bits edgeColors (4*(13*y+x)) 4
  else 15

def largeColor (largeColors i : Nat) : Nat := bits largeColors (4*i) 4

def colorBit (v c : Nat) : Nat := 1 <<< (13*v+c)

/-- Vertex-disjointness/properness accumulator.  Lanes are 13 bits per vertex. -/
def properPairsGo : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, _ => true
  | (x,y) :: ps, edgeColors, seen =>
    let c := edgeColor edgeColors x y
    if 13 ≤ c then false
    else
      let xybits := colorBit x c ||| colorBit y c
      if (seen &&& xybits) != 0 then false
      else properPairsGo ps edgeColors (seen ||| xybits)

/-- All upward pairs of vertices, in pairId order. -/
def allPairs13 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,10),(9,11),(9,12),(10,11),(10,12),(11,12)]

def properEdgeColorsOK (edgeColors : Nat) : Bool := properPairsGo allPairs13 edgeColors 0

def allVerts13 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]

/-- Check that color `c` of block `b` never appears on a crossing edge. -/
def internalCrossY (edgeColors b c x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys =>
    (if y = x || b.testBit y then true else decide (edgeColor edgeColors x y ≠ c)) &&
      internalCrossY edgeColors b c x ys

def internalCrossX (edgeColors b c : Nat) : List Nat → Bool
  | [] => true
  | x :: xs =>
    (if b.testBit x then internalCrossY edgeColors b c x allVerts13 else true) &&
    internalCrossX edgeColors b c xs

def popcount13 (m : Nat) : Nat := (allVerts13.filter fun x => m.testBit x).length

def blockShapeOK (m : Nat) : Bool :=
  decide (m < 8192) && decide (3 ≤ popcount13 m) && decide (popcount13 m ≤ 5)

def sortedNodup : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => decide (x < y) && sortedNodup (y :: ys)

/-- Distinct large-block colors plus the internal/no-crossing condition.  The nibble lane
is aligned with the row order. -/
def internalBlocksGo (edgeColors largeColors : Nat) : Nat → List Nat → Nat → Bool
  | _, [], _ => true
  | idx, b :: bs, seen =>
    let c := largeColor largeColors idx
    if 13 ≤ c then false
    else if seen.testBit c then false
    else
      internalCrossX edgeColors b c allVerts13 &&
        internalBlocksGo edgeColors largeColors (idx+1) bs (seen ||| (1 <<< c))

def internalFactorizationRowOK (row : List Nat) (edgeColors largeColors : Nat) : Bool :=
  decide (6 ≤ row.length) && decide (row.length ≤ 11) &&
  sortedNodup row && row.all blockShapeOK &&
  properEdgeColorsOK edgeColors &&
  internalBlocksGo edgeColors largeColors 0 row 0

end E19InternalFactorizationCompute
