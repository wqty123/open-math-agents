set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

def getN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n+1 => getN xs n

def setN : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, y => y :: xs
  | x :: xs, n+1, y => x :: setN xs n y

def bvNot (ones x : Nat) : Nat := Nat.xor ones x
def bvAnd (x y : Nat) : Nat := Nat.land x y
def bvOr (x y : Nat) : Nat := Nat.lor x y

def pairIndicesB (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

def coverPairGo (i j : Nat) : List (List Nat) → Nat
  | [] => 0
  | slot :: rest =>
    Nat.lor (Nat.land (getN slot i) (getN slot j)) (coverPairGo i j rest)

def pairSlotPlanes (ones active i j : Nat) : List Nat :=
  (List.range 13).map fun v =>
    if v = i || v = j then active else 0

def fixedPairPlanesGo (ones : Nat) (bigSlots : List (List Nat)) : List (Nat × Nat) → List (List Nat)
  | [] => []
  | ij :: rest =>
    let active := bvNot ones (coverPairGo ij.1 ij.2 bigSlots)
    pairSlotPlanes ones active ij.1 ij.2 :: fixedPairPlanesGo ones bigSlots rest

def fixedObjectPlanes (ones : Nat) (bigSlots : List (List Nat)) : List (List Nat) :=
  bigSlots ++ fixedPairPlanesGo ones bigSlots (pairIndicesB 13)

def colorSel (ones : Nat) (cb : List Nat) (c : Nat) : Nat :=
  let p0 := getN cb 0
  let p1 := getN cb 1
  let p2 := getN cb 2
  let p3 := getN cb 3
  let q0 := if (c &&& 1) = 0 then bvNot ones p0 else p0
  let q1 := if (c &&& 2) = 0 then bvNot ones p1 else p1
  let q2 := if (c &&& 4) = 0 then bvNot ones p2 else p2
  let q3 := if (c &&& 8) = 0 then bvNot ones p3 else p3
  Nat.land q0 (Nat.land q1 (Nat.land q2 q3))

def invalidColorPlane (ones : Nat) (cb : List Nat) : Nat :=
  Nat.land (getN cb 3) (Nat.land (getN cb 2) (Nat.lor (getN cb 1) (getN cb 0)))

def invalidColorsGo (ones : Nat) : List (List Nat) → Nat
  | [] => 0
  | cb :: rest => Nat.lor (invalidColorPlane ones cb) (invalidColorsGo ones rest)


def foldOrB : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.lor x (foldOrB xs)

def invalidColorsPlane (ones : Nat) (colors : List (List Nat)) : Nat :=
  foldOrB (colors.map fun cb => invalidColorPlane ones cb)

def zeroOcc : List Nat := List.replicate 169 0

def updateVertices (ones : Nat) (obj cb : List Nat) (sel : Nat) :
    Nat → Nat → Nat → List Nat → Nat → List Nat × Nat
  | 0, _, _, occ, coll => (occ, coll)
  | fuel+1, v, idx, occ, coll =>
    let present := getN obj v
    let add := Nat.land sel present
    let old := getN occ idx
    let coll2 := Nat.lor coll (Nat.land old add)
    let occ2 := setN occ idx (Nat.lor old add)
    updateVertices ones obj cb sel fuel (v+1) (idx+1) occ2 coll2

def updateColors (ones : Nat) (obj cb : List Nat) :
    Nat → Nat → Nat → List Nat → Nat → List Nat × Nat
  | 0, _, _, occ, coll => (occ, coll)
  | fuel+1, c, idx, occ, coll =>
    let sel := colorSel ones cb c
    let r := updateVertices ones obj cb sel 13 0 idx occ coll
    updateColors ones obj cb fuel (c+1) (idx+13) r.1 r.2

def validateSlotsGo (ones : Nat) :
    List (List Nat) → List (List Nat) → List Nat → Nat → List Nat × Nat
  | [], [], occ, coll => (occ, coll)
  | obj :: objs, cb :: cbs, occ, coll =>
    let r := updateColors ones obj cb 13 0 0 occ coll
    validateSlotsGo ones objs cbs r.1 r.2
  | _, _, occ, coll => (occ, coll)

def bitplaneFixedColorOK (ones : Nat) (bigSlots : List (List Nat)) (colors : List (List Nat)) : Bool :=
  let objs := fixedObjectPlanes ones bigSlots
  let r := validateSlotsGo ones objs colors zeroOcc 0
  let badColors := invalidColorsPlane ones colors
  decide (r.2 = 0) && decide (badColors = 0)


def interObjectGo : Nat → List Nat → List Nat → Nat → Nat
  | 0, _, _, acc => acc
  | fuel+1, a, b, acc =>
    interObjectGo fuel a b (Nat.lor acc (Nat.land (getN a fuel) (getN b fuel)))

def interObject (a b : List Nat) : Nat :=
  foldOrB ((List.range 13).map fun v => Nat.land (getN a v) (getN b v))

def colorEqPlane (ones : Nat) (a b : List Nat) : Nat :=
  let eq0 := bvNot ones (Nat.xor (getN a 0) (getN b 0))
  let eq1 := bvNot ones (Nat.xor (getN a 1) (getN b 1))
  let eq2 := bvNot ones (Nat.xor (getN a 2) (getN b 2))
  let eq3 := bvNot ones (Nat.xor (getN a 3) (getN b 3))
  Nat.land eq0 (Nat.land eq1 (Nat.land eq2 eq3))

def pairCollision (ones : Nat) (obja cbA objb cbB : List Nat) : Nat :=
  Nat.land (colorEqPlane ones cbA cbB) (interObject obja objb)

def collisionsWithGo (ones : Nat) (obja cbA : List Nat) :
    List (List Nat) → List (List Nat) → Nat → Nat
  | [], [], acc => acc
  | objb :: objs, cbB :: cbs, acc =>
    collisionsWithGo ones obja cbA objs cbs
      (Nat.lor acc (pairCollision ones obja cbA objb cbB))
  | _, _, acc => acc

def collisionsAllGo (ones : Nat) :
    List (List Nat) → List (List Nat) → Nat → Nat
  | [], [], acc => acc
  | obja :: objs, cbA :: cbs, acc =>
    let acc2 := collisionsWithGo ones obja cbA objs cbs acc
    collisionsAllGo ones objs cbs acc2
  | _, _, acc => acc

def bitplaneFixedColorPairwiseOK (ones : Nat) (bigSlots : List (List Nat)) (colors : List (List Nat)) : Bool :=
  let objs := fixedObjectPlanes ones bigSlots
  let coll := collisionsAllGo ones objs colors 0
  let badColors := invalidColorsPlane ones colors
  decide (coll = 0) && decide (badColors = 0)

def rowIndexPairsB (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    (List.range' (i+1) (n-i-1)).map fun j => (i,j)

def pairwiseCollisionPlane (ones : Nat) (objs colors : List (List Nat)) : Nat :=
  foldOrB ((rowIndexPairsB objs.length).map fun ij =>
    pairCollision ones (objs.getD ij.1 []) (colors.getD ij.1 [])
      (objs.getD ij.2 []) (colors.getD ij.2 []))

def bitplaneFixedColorPairwiseFastOK (ones : Nat) (bigSlots : List (List Nat)) (colors : List (List Nat)) : Bool :=
  let objs := fixedObjectPlanes ones bigSlots
  let coll := pairwiseCollisionPlane ones objs colors
  let badColors := invalidColorsPlane ones colors
  decide (coll = 0) && decide (badColors = 0)
