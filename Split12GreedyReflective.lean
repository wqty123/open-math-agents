import SplitCertificateCompute

/-!
Deterministic greedy reconstruction of residual support-twelve split colorings.

This mirrors the external MRV experiment on rotations where no backtracking occurs.  It is not a
trusted solver: reconstructed colors are still validated by `splitCertificateOK`.
-/

namespace Split12Greedy

open SplitCert

def allMask (n : Nat) : Nat := (1 <<< n) - 1

def complementMask (n x : Nat) : Nat := allMask n ^^^ x

def bitPositions (n m : Nat) : List Nat :=
  (List.range n).filter fun i => m.testBit i

def listSet (xs : List Nat) (i x : Nat) : List Nat := xs.set i x

def lineDomain (m : Nat) : Nat :=
  let ps := bitPositions 12 m
  let mn := ps.headD 0
  let mx := ps.getD (ps.length - 1) 0
  -- Bit `p` is positive position `p+1`; color `c` is allowed exactly when
  -- `c < minimum positive` or `maximum positive ≤ c`.
  (List.range 12).foldl
    (fun acc c => if c ≤ mn || mx + 1 ≤ c then acc ||| (1 <<< c) else acc) 0

def addColorToLine (used : List Nat) (line c : Nat) : List Nat :=
  (bitPositions 12 line).foldl
    (fun us v => listSet us v ((us.getD v 0) ||| (1 <<< c))) used

def usedMaskForLine (used : List Nat) (line : Nat) : Nat :=
  (bitPositions 12 line).foldl (fun acc v => acc ||| used.getD v 0) 0

def adjacencyLists (lines : List Nat) : List (List Nat) :=
  (List.range lines.length).map fun i =>
    (List.range lines.length).filter fun j =>
      i ≠ j && (lines.getD i 0 &&& lines.getD j 0) ≠ 0

def availMask (lines domains used : List Nat) (i : Nat) : Nat :=
  (domains.getD i 0) &&& complementMask 12 (usedMaskForLine used (lines.getD i 0))

def chooseVariable (lines domains used assign : List Nat) (adjlists : List (List Nat)) : Option (Nat × Nat) :=
  (List.range lines.length).foldl
    (fun best i =>
      if assign.getD i 15 = 15 then
        let av := availMask lines domains used i
        let cnt := (bitPositions 12 av).length
        match best with
        | none => some (i,av)
        | some (bi,bav) =>
          let bcnt := (bitPositions 12 bav).length
          if cnt < bcnt ||
              (cnt = bcnt && (adjlists.getD i []).length > (adjlists.getD bi []).length) then
            some (i,av)
          else some (bi,bav)
      else best)
    none

def forwardOK (lines domains used assign : List Nat) (adjlists : List (List Nat)) (i c : Nat) : Bool :=
  let used' := addColorToLine used (lines.getD i 0) c
  (adjlists.getD i []).all fun j =>
    if j = i || assign.getD j 15 ≠ 15 then true
    else decide (availMask lines domains used' j ≠ 0)

def chooseColor (lines domains used assign : List Nat) (adjlists : List (List Nat)) (i av : Nat) : Option Nat :=
  (List.range 12).find? fun c => av.testBit c && forwardOK lines domains used assign adjlists i c

def greedyStep (lines domains used assign : List Nat) (adjlists : List (List Nat)) : Option (List Nat × List Nat) :=
  match chooseVariable lines domains used assign adjlists with
  | none => some (used,assign)
  | some (i,av) =>
    match chooseColor lines domains used assign adjlists i av with
    | none => none
    | some c =>
      some (addColorToLine used (lines.getD i 0) c, listSet assign i c)

def greedyAux (lines domains : List Nat) (adjlists : List (List Nat)) :
    Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, used, assign =>
    if assign.all fun c => c ≠ 15 then some assign
    else
      match greedyStep lines domains used assign adjlists with
      | none => none
      | some (used',assign') => greedyAux lines domains adjlists fuel used' assign'

def greedySplitColors (blocks : List Nat) : Option (List Nat) :=
  let lines := completionLines 12 blocks
  let domains := lines.map lineDomain
  let adjlists := adjacencyLists lines
  let used0 := (List.range 12).map fun _ => 0
  let assign0 := (List.range lines.length).map fun _ => 15
  greedyAux lines domains adjlists (lines.length + 1) used0 assign0

def greedyPackedSplitColors (blocks : List Nat) : Option Nat :=
  (greedySplitColors blocks).map (packFixed 4)

end Split12Greedy
