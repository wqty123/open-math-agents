import ExactFiveCertificateCompute

/-!
Deterministic greedy exact-five pair-color reconstruction.

This is a computational certificate compressor, not a trusted solver: the colors it returns are
still checked by `exactFivePackedCertificateOK`.  The implementation intentionally mirrors the
C++ deterministic MRV/tie-breaking experiment on rows where no backtracking occurs.
-/

namespace ExactFiveGreedy

open SplitCert
open ExactFiveCert

def allMask (n : Nat) : Nat := (1 <<< n) - 1

def complementMask (n x : Nat) : Nat := allMask n ^^^ x

def bitPositions (n m : Nat) : List Nat :=
  (List.range n).filter fun i => m.testBit i

def endpointPair (m : Nat) : Nat × Nat :=
  match bitPositions 13 m with
  | u :: v :: _ => (u,v)
  | _ => (0,0)

def rotMask13 (rot b : Nat) : Nat :=
  (List.range 13).foldl
    (fun acc v => if b.testBit v then acc ||| (1 <<< ((v + rot) % 13)) else acc) 0

def listSet (xs : List Nat) (i x : Nat) : List Nat := xs.set i x

def listGet (xs : List Nat) (i fallback : Nat) : Nat := xs.getD i fallback

def largeColorVertexMasks (blocks largeColors : List Nat) : List Nat :=
  (List.range 5).map fun c =>
    (blocks.zip largeColors).foldl
      (fun acc bc => if bc.2 = c then acc ||| bc.1 else acc) 0

def colorMaskAtVertex (largeColorMasks : List Nat) (v : Nat) : Nat :=
  (List.range 13).foldl
    (fun acc c =>
      if (largeColorMasks.getD c 0).testBit v then acc ||| (1 <<< c) else acc) 0

def edgeBase (largeColorMasks : List Nat) (edge : Nat) : Nat :=
  let (u,v) := endpointPair edge
  complementMask 13 (colorMaskAtVertex largeColorMasks u ||| colorMaskAtVertex largeColorMasks v)

def incidentEdges (edges : List Nat) : List (List Nat) :=
  (List.range 13).map fun v =>
    (List.range edges.length).filter fun i =>
      match endpointPair (edges.getD i 0) with
      | (u,w) => u = v || w = v

def availMask (edges bases used _assign : List Nat) (i : Nat) : Nat :=
  let (u,v) := endpointPair (edges.getD i 0)
  (bases.getD i 0) &&& complementMask 13 ((used.getD u 0) ||| (used.getD v 0))

def chooseVariable (edges bases used assign : List Nat) : Option (Nat × Nat) :=
  let start : Option (Nat × Nat) := none
  (List.range edges.length).foldl
    (fun best i =>
      if assign.getD i 15 = 15 then
        let av := availMask edges bases used assign i
        let cnt := (bitPositions 13 av).length
        match best with
        | none => some (i,av)
        | some (bi,bav) =>
          if cnt < (bitPositions 13 bav).length then some (i,av) else some (bi,bav)
      else best)
    start

def forwardOK (edges bases used assign : List Nat) (inc : List (List Nat)) (i c : Nat) : Bool :=
  let edge := edges.getD i 0
  let (u,v) := endpointPair edge
  let usedU := (used.getD u 0) ||| (1 <<< c)
  let usedV := (used.getD v 0) ||| (1 <<< c)
  let checkVertex (w newMask : Nat) : Bool :=
    ((inc.getD w [])).all fun j =>
      if j = i || assign.getD j 15 ≠ 15 then true
      else
        let (a,b) := endpointPair (edges.getD j 0)
        let mu := if a = w then newMask else used.getD a 0
        let mb := if b = w then newMask else used.getD b 0
        decide ((bases.getD j 0) &&& complementMask 13 (mu ||| mb) ≠ 0)
  checkVertex u usedU && checkVertex v usedV

def chooseColor (edges bases used assign : List Nat) (inc : List (List Nat)) (i av : Nat) : Option Nat :=
  (List.range 13).find? fun c => av.testBit c && forwardOK edges bases used assign inc i c

def greedyAssignStep (edges bases used assign : List Nat) (inc : List (List Nat)) : Option (List Nat × List Nat) :=
  match chooseVariable edges bases used assign with
  | none => some (used,assign)
  | some (i,av) =>
    match chooseColor edges bases used assign inc i av with
    | none => none
    | some c =>
      let (u,v) := endpointPair (edges.getD i 0)
      let used' := listSet (listSet used u ((used.getD u 0) ||| (1 <<< c))) v ((used.getD v 0) ||| (1 <<< c))
      some (used', listSet assign i c)

def greedyAssignAux (edges bases : List Nat) (inc : List (List Nat)) : Nat → List Nat → List Nat → Option (List Nat)
  | 0, _, _ => none
  | fuel+1, used, assign =>
    if assign.all fun c => c ≠ 15 then some assign
    else
      match greedyAssignStep edges bases used assign inc with
      | none => none
      | some (used',assign') => greedyAssignAux edges bases inc fuel used' assign'

def greedyPairColors (blocks largeColors : List Nat) : Option (List Nat) :=
  let edges := pairLines 13 blocks
  let cm := largeColorVertexMasks blocks largeColors
  let bases := edges.map (edgeBase cm)
  let inc := incidentEdges edges
  let assign0 := (List.range edges.length).map fun _ => 15
  let used0 := (List.range 13).map fun _ => 0
  greedyAssignAux edges bases inc (edges.length + 1) used0 assign0

def rotateListMasks13 (rot : Nat) (blocks : List Nat) : List Nat := blocks.map (rotMask13 rot)

def lookupMaskColor (zipped : List (Nat × Nat)) (m : Nat) : Option Nat :=
  match zipped.find? fun mc => mc.1 = m with
  | none => none
  | some mc => some mc.2

/-- Rotate forward, greedily solve, then transport edge colors back to the original orientation. -/
def greedyPairColorsRotated (rot : Nat) (blocks largeColors : List Nat) : Option (List Nat) :=
  let blocksR := rotateListMasks13 rot blocks
  match greedyPairColors blocksR largeColors with
  | none => none
  | some colorsR =>
    let inv := (13 - rot % 13) % 13
    let z := ((pairLines 13 blocksR).zip colorsR).map fun mc => (rotMask13 inv mc.1, mc.2)
    (pairLines 13 blocks).mapM fun e => lookupMaskColor z e

def greedyPackedPairRotated (rot : Nat) (blocks largeColors : List Nat) : Option Nat :=
  (greedyPairColorsRotated rot blocks largeColors).map (SplitCert.packFixed 4)

end ExactFiveGreedy
