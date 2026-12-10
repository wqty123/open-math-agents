import ExactFiveCertificateCompute

/-!
Deterministic greedy reconstruction of exact-five large-block colors.

As with the pair solver, this is an untrusted computational oracle: reconstructed colors are still
checked by `exactFivePackedCertificateOK`.  On rows where the external large-color solver needs no
backtracking, the packed large-color payload can be omitted entirely and recomputed here.
-/

namespace ExactFiveLargeGreedy

open SplitCert

def forbiddenMask (adj assign : List Nat) (i : Nat) : Nat :=
  (List.range assign.length).foldl
    (fun acc j =>
      if (adj.getD i 0).testBit j && assign.getD j 15 ≠ 15 then
        acc ||| (1 <<< assign.getD j 15)
      else acc) 0

def forbiddenCount (adj assign : List Nat) (i : Nat) : Nat :=
  ((List.range 5).filter fun c => (forbiddenMask adj assign i).testBit c).length

/-- First maximum-forbidden-count unassigned variable, matching the deterministic large-color
MRV heuristic. -/
def chooseLargeVariable (adj assign : List Nat) : Option (Nat × Nat) :=
  (List.range assign.length).foldl
    (fun best i =>
      if assign.getD i 15 = 15 then
        let fm := forbiddenMask adj assign i
        let cnt := forbiddenCount adj assign i
        match best with
        | none => some (i,fm,cnt)
        | some (_,_,bcnt) =>
          if bcnt < cnt then some (i,fm,cnt) else best
      else best)
    (none : Option (Nat × Nat × Nat)) |> fun r =>
      match r with
      | none => none
      | some (i,fm,_) => some (i,fm)

def firstLargeColor (fm : Nat) : Option Nat :=
  (List.range 5).find? fun c => !(fm.testBit c)

def greedyLargeStep (adj assign : List Nat) : Option (List Nat) :=
  match chooseLargeVariable adj assign with
  | none => some assign
  | some (i,fm) =>
    match firstLargeColor fm with
    | none => none
    | some c => some (assign.set i c)

def greedyLargeAux (adj : List Nat) : Nat → List Nat → Option (List Nat)
  | 0, _ => none
  | fuel+1, assign =>
    if assign.all fun c => c ≠ 15 then some assign
    else
      match greedyLargeStep adj assign with
      | none => none
      | some assign' => greedyLargeAux adj fuel assign'

def largeAdjacency (blocks : List Nat) : List Nat :=
  (List.range blocks.length).map fun i =>
    ((List.range blocks.length).filter fun j =>
      i ≠ j && (blocks.getD i 0 &&& blocks.getD j 0) ≠ 0).foldl
      (fun acc j => acc ||| (1 <<< j)) 0

def greedyLargeColors (blocks : List Nat) : Option (List Nat) :=
  let assign0 := (List.range blocks.length).map fun _ => 15
  greedyLargeAux (largeAdjacency blocks) (blocks.length + 1) assign0

def greedyPackedLargeColors (blocks : List Nat) : Option Nat :=
  (greedyLargeColors blocks).map (SplitCert.packFixed 3)

end ExactFiveLargeGreedy
