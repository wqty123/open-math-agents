import E19m.SplitCompute

/-!
Pure deterministic greedy terminal-coloring replay.
The greedy procedure is only an untrusted color-producer: every produced packed
assignment is rechecked with `colorCertificateOK`, so no correctness proof of the
search procedure is needed.
-/

namespace E19GreedyTerminal

open E19Split

def permTable : List (List Nat) :=
[[0,1,2,3,4,5,6,7,8,9,10,11,12],
 [1,10,9,5,11,2,3,7,8,4,0,12,6],
 [9,0,3,12,6,5,7,10,1,11,4,2,8],
 [0,9,4,8,6,3,2,12,7,5,10,1,11],
 [10,1,2,6,3,5,12,9,11,0,4,8,7],
 [10,2,0,7,4,6,9,8,11,1,12,3,5],
 [9,6,3,2,10,0,12,11,4,1,7,8,5],
 [1,6,5,2,3,10,0,7,4,11,8,9,12],
 [6,9,7,1,5,8,10,12,0,11,3,2,4],
 [0,9,2,3,5,12,7,4,10,6,8,11,1],
 [8,6,11,2,3,0,4,9,1,5,10,12,7],
 [7,10,12,8,2,9,6,5,3,1,4,11,0],
 [11,10,4,5,7,6,9,1,8,0,3,2,12],
 [6,2,4,7,8,12,11,3,10,9,0,1,5],
 [7,3,5,2,9,12,11,4,1,6,8,0,10],
 [10,6,4,12,9,3,5,1,11,7,8,0,2],
 [12,5,8,4,7,1,6,11,0,3,10,2,9],
 [1,9,12,8,3,11,5,4,6,7,0,2,10],
 [8,9,12,2,3,6,10,4,0,5,1,11,7],
 [1,8,7,0,6,11,3,4,2,12,9,5,10]]

def applyPermGo (p : List Nat) (mask : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | v :: vs, acc =>
      applyPermGo p mask vs
        (if mask.testBit v then acc ||| bit (p.getD v 0) else acc)

def applyPerm (p : List Nat) (mask : Nat) : Nat :=
  applyPermGo p mask (List.range 13) 0

def firstClear (limit forbidden : Nat) : Option Nat :=
  (List.range limit).find? fun c => !forbidden.testBit c

def bigStep (done : List (Nat × Nat)) (mask : Nat) : Option Nat :=
  let forbidden := done.foldl (fun acc mc =>
    if (mask &&& mc.1) != 0 then acc ||| bit mc.2 else acc) 0
  firstClear 7 forbidden

def bigAssignGo : List Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], acc => some acc.reverse
  | mask :: rest, acc =>
      match bigStep acc mask with
      | some c => bigAssignGo rest ((mask,c) :: acc)
      | none => none

def bigAssign (lines : List Nat) : Option (List (Nat × Nat)) :=
  bigAssignGo lines []

def touches (mask u v : Nat) : Bool :=
  mask.testBit u || mask.testBit v

def pairForbid (bigcolored : List (Nat × Nat)) (used : List Nat) (u v : Nat) : Nat :=
  let uv := (used.getD u 0) ||| (used.getD v 0)
  bigcolored.foldl (fun acc mc =>
    if touches mc.1 u v then acc ||| bit mc.2 else acc) uv

def pairAssignGo (bigcolored : List (Nat × Nat)) :
    List (Nat × Nat) → List Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | [], _, acc => some acc.reverse
  | (u,v) :: rest, used, acc =>
      let pmask := bit u ||| bit v
      if bigcolored.any fun mc => covers mc.1 pmask then
        pairAssignGo bigcolored rest used acc
      else
        match firstClear 13 (pairForbid bigcolored used u v) with
        | none => none
        | some c =>
            let used := used.set u ((used.getD u 0) ||| bit c)
            let used := used.set v ((used.getD v 0) ||| bit c)
            pairAssignGo bigcolored rest used ((pmask,c) :: acc)

def pairAssign (bigcolored : List (Nat × Nat)) : Option (List (Nat × Nat)) :=
  pairAssignGo bigcolored (pairIndicesX 13) (List.replicate 13 0) []

def packColorsGo : List (Nat × Nat) → Nat → Nat
  | [], acc => acc
  | (c,i) :: rest, acc => packColorsGo rest (acc ||| (c <<< (4*i)))

def packColors (colors : List Nat) : Nat :=
  packColorsGo colors.zipIdx 0

def lookupColor : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (m,c) :: rest, q => if m = q then some c else lookupColor rest q

/-- Validate a greedy coloring in the original vertex labeling.  The vertex
permutation is only a search heuristic: big-line colors are transported back by row
position, pair colors by the permuted pair masks, and the final packed assignment is
checked directly against the unpermuted `completeBlocks`. -/
def greedyPackedOriginal (p : List Nat) (lines : List Nat) : Option Nat :=
  let permuted := lines.map (applyPerm p)
  match bigAssign permuted with
  | none => none
  | some bigcolored =>
      match pairAssign bigcolored with
      | none => none
      | some permutedPairColors =>
          let bigcolors := bigcolored.map Prod.snd
          let pairMasks := implicitPairBlocks 13 lines
          let paircolors? := pairMasks.map fun pm =>
            lookupColor permutedPairColors (applyPerm p pm)
          if paircolors?.any Option.isNone then none else
            let paircolors := paircolors?.map fun x => x.getD 0
            let packed := packColors (bigcolors ++ paircolors)
            let blocks := completeBlocks 13 lines
            if unionColorCertificateOK 13 blocks packed then some packed else none

def greedyPackedPerm (pi : Nat) (large : List Nat) : Option Nat :=
  greedyPackedOriginal (permTable.getD pi []) large

def firstSomePerm : List Nat → List Nat → Option Nat
  | [], _ => none
  | pi :: rest, large =>
      match greedyPackedPerm pi large with
      | some packed => some packed
      | none => firstSomePerm rest large

def greedyPacked3 (large : List Nat) : Option Nat :=
  firstSomePerm [0,1,2] large

def directGreedyOK3 (large : List Nat) : Bool :=
  (greedyPacked3 large).isSome

def greedyPacked20 (large : List Nat) : Option Nat :=
  firstSomePerm [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] large

def directGreedyOK20 (large : List Nat) : Bool :=
  (greedyPacked20 large).isSome

end E19GreedyTerminal
