import Init

namespace E19SplitColoringCompute

def bits (x pos len : Nat) : Nat := (x >>> pos) &&& ((1 <<< len) - 1)

def colorBit (v c : Nat) : Nat := 1 <<< (13*v+c)

def allVerts13 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]

def allPairs13 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(0,10),(0,11),(0,12),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(1,8),(1,9),(1,10),(1,11),(1,12),(2,3),(2,4),(2,5),(2,6),(2,7),(2,8),(2,9),(2,10),(2,11),(2,12),(3,4),(3,5),(3,6),(3,7),(3,8),(3,9),(3,10),(3,11),(3,12),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(4,11),(4,12),(5,6),(5,7),(5,8),(5,9),(5,10),(5,11),(5,12),(6,7),(6,8),(6,9),(6,10),(6,11),(6,12),(7,8),(7,9),(7,10),(7,11),(7,12),(8,9),(8,10),(8,11),(8,12),(9,10),(9,11),(9,12),(10,11),(10,12),(11,12)]

def sortedNodup : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => decide (x < y) && sortedNodup (y :: ys)

def popcount13 (m : Nat) : Nat := (allVerts13.filter fun x => m.testBit x).length

def blockShapeOK (m : Nat) : Bool :=
  decide (m < 8192) && decide (3 ≤ popcount13 m) && decide (popcount13 m ≤ 5)

def permValsGo (seen : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
    if 13 ≤ p then false
    else if seen.testBit p then false
    else permValsGo (seen ||| (1 <<< p)) ps

def permOK (perm : List Nat) : Bool :=
  decide (perm.length = 13) && permValsGo 0 perm

/-- Mark every pair contained in one block; fails if the pair was already covered. -/
def coverBlockGo (m : Nat) : Nat → List (Nat × Nat) → Nat → Option Nat
  | _, [], covered => some covered
  | idx, (x,y) :: ps, covered =>
    if m.testBit x && m.testBit y then
      if covered.testBit idx then none
      else coverBlockGo m (idx+1) ps (covered ||| (1 <<< idx))
    else coverBlockGo m (idx+1) ps covered

def coverBlocksGo : List Nat → Nat → Option Nat
  | [], covered => some covered
  | m :: ms, covered =>
    match coverBlockGo m 0 allPairs13 covered with
    | none => none
    | some covered2 => coverBlocksGo ms covered2

/-- Vertex positions and vertex list of a block mask.  The accumulated list order is irrelevant. -/
def maskVertsGo (perm : List Nat) (m : Nat) : List Nat → Nat × Nat × List Nat
  | [] => (13,0,[])
  | v :: vs =>
    let (mn,mx,acc) := maskVertsGo perm m vs
    if m.testBit v then
      let p := (perm.getD v 15) + 1
      (min mn p, max mx p, v :: acc)
    else (mn,mx,acc)

/-- Check the split inequality and vertex-color properness for one line,
then mark its `(vertex,color)` bits. -/
def checkLineGo (perm : List Nat) (c mn mx : Nat) : List Nat → Nat → Option Nat
  | [], seen => some seen
  | v :: vs, seen =>
    let bit := colorBit v c
    if (seen &&& bit) != 0 then none
    else checkLineGo perm c mn mx vs (seen ||| bit)

def checkMaskLine (perm : List Nat) (m c seen : Nat) : Option Nat :=
  if 13 ≤ c then none
  else
    let (mn,mx,vs) := maskVertsGo perm m allVerts13
    if c < mn || mx ≤ c then checkLineGo perm c mn mx vs seen else none

def checkPairLine (perm : List Nat) (x y c seen : Nat) : Option Nat :=
  if 13 ≤ c then none
  else
    let px := (perm.getD x 15) + 1
    let py := (perm.getD y 15) + 1
    let mn := min px py
    let mx := max px py
    if c < mn || mx ≤ c then checkLineGo perm c mn mx [x,y] seen else none

/-- Consume the colors of the large blocks, in row order. -/
def largeLinesGo (perm : List Nat) : List Nat → List Nat → Nat → Option (Nat × List Nat)
  | [], cs, seen => some (seen,cs)
  | _ :: _, [], _ => none
  | m :: ms, c :: cs, seen =>
    match checkMaskLine perm m c seen with
    | none => none
    | some seen2 => largeLinesGo perm ms cs seen2

/-- Consume colors of exactly the uncovered pair lines in lexicographic pair order. -/
def pairLinesGo (perm : List Nat) (covered : Nat) : Nat → List (Nat × Nat) → List Nat → Nat → Option (Nat × List Nat)
  | _, [], cs, seen => some (seen,cs)
  | idx, (x,y) :: ps, cs, seen =>
    if covered.testBit idx then pairLinesGo perm covered (idx+1) ps cs seen
    else
      match cs with
      | [] => none
      | c :: cs2 =>
        match checkPairLine perm x y c seen with
        | none => none
        | some seen2 => pairLinesGo perm covered (idx+1) ps cs2 seen2

def splitColoringRowOK (row perm colors : List Nat) : Bool :=
  decide (6 ≤ row.length) && decide (row.length ≤ 11) &&
  sortedNodup row && row.all blockShapeOK && permOK perm &&
  match coverBlocksGo row 0 with
  | none => false
  | some covered =>
    match largeLinesGo perm row colors 0 with
    | none => false
    | some (seen,cs) =>
      match pairLinesGo perm covered 0 allPairs13 cs seen with
      | none => false
      | some (_,rest) => rest.isEmpty

end E19SplitColoringCompute
