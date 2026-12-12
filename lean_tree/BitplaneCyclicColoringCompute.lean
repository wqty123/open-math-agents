import BitplaneFixedColoringCompute

set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace BitplaneCyclicColoringCompute

/-- Plane whose bits are active exactly where a four-bit color plane equals constant `c`. -/
def colorEqConstPlane (ones : Nat) (bits : List Nat) (c : Nat) : Nat :=
  (if c.testBit 0 then getN bits 0 else bvNot ones (getN bits 0)) &&&
  (if c.testBit 1 then getN bits 1 else bvNot ones (getN bits 1)) &&&
  (if c.testBit 2 then getN bits 2 else bvNot ones (getN bits 2)) &&&
  (if c.testBit 3 then getN bits 3 else bvNot ones (getN bits 3))

def coverPairPlanes (slots : List (List Nat)) : List Nat :=
  (pairIndicesB 13).map fun ij => coverPairGo ij.1 ij.2 slots

/-- Bad intersections between two large slots carrying the same color.
This is exactly the pairwise fixed-slot collision checker restricted to large slots. -/
def largeLargeBadPlane (ones : Nat) (slots colors : List (List Nat)) : Nat :=
  pairwiseCollisionPlane ones slots colors

/-- Bad intersections between a large slot and an active round-robin implicit pair. -/
def largePairBadPlane (ones : Nat) (slots colors : List (List Nat)) (covers : List Nat) : Nat :=
  foldOrB ((List.range slots.length).flatMap fun si =>
    (pairIndicesB 13).zipIdx.map fun pxi =>
      let ij := pxi.1
      let qi := pxi.2
      let slot := slots.getD si []
      let hit := (getN slot ij.1) ||| (getN slot ij.2)
      let active := bvNot ones (covers.getD qi 0)
      hit &&& active &&&
        colorEqConstPlane ones (colors.getD si []) ((ij.1 + ij.2) % 13))

def cyclicBigBadPlane (ones : Nat) (slots colors : List (List Nat)) : Nat :=
  invalidColorsPlane ones colors |||
  largeLargeBadPlane ones slots colors |||
  largePairBadPlane ones slots colors (coverPairPlanes slots)

def digitLt13BadPlane (bits : List Nat) : Nat :=
  invalidColorPlane 0 bits

def permDigitsBadPlane (ones : Nat) (pd : List (List Nat)) : Nat :=
  invalidColorsPlane ones pd |||
  foldOrB ((pairIndicesB pd.length).map fun ab =>
    colorEqPlane ones (pd.getD ab.1 []) (pd.getD ab.2 []))

def permSelectPlanes (ones : Nat) (pd : List (List Nat)) : List (List Nat) :=
  (List.range 13).map fun x =>
    (List.range 13).map fun q =>
      colorEqConstPlane ones (pd.getD x []) q

def applyPermMaskPlanes (slots : List (List Nat)) (sel : List (List Nat)) : List (List Nat) :=
  slots.map fun slot =>
    (List.range 13).map fun q =>
      foldOrB ((List.range 13).map fun x =>
        (getN slot x) &&& (getN (sel.getD x []) q))

def cyclicBigPlaneOK (ones : Nat) (slots colors : List (List Nat)) : Bool :=
  cyclicBigBadPlane ones slots colors == 0

def cyclicBigPlaneOKOfRaw (ones : Nat) (rawSlots : List (List Nat)) (pd : List (List Nat)) (colors : List (List Nat)) : Bool :=
  permDigitsBadPlane ones pd == 0 &&
    cyclicBigPlaneOK ones (applyPermMaskPlanes rawSlots (permSelectPlanes ones pd)) colors

/-- Bits in the half-open interval `[lo,hi)`. -/
def runPlane (lo hi : Nat) : Nat := (1 <<< hi) - (1 <<< lo)

/-- Reconstruct a bitplane from half-open one-runs. -/
def planesOfRuns : List (Nat × Nat) → Nat
  | [] => 0
  | (lo,hi) :: rs => runPlane lo hi ||| planesOfRuns rs

/-- Lane-wise conjunction of bitplanes, with `ones` as the empty conjunction. -/
def foldAndB (ones : Nat) : List Nat → Nat
  | [] => ones
  | x :: xs => x &&& foldAndB ones xs

/-- Coverage matrix indexed directly by vertex pairs. -/
def coverMatrixPlanes (slots : List (List Nat)) : List (List Nat) :=
  (List.range 13).map fun x =>
    (List.range 13).map fun z => coverPairGo x z slots

/-- Plane-wise colors available to one large slot under cyclic partner coverage. -/
def availableColorPlanes (ones : Nat) (covers : List (List Nat)) (slot : List Nat) : List Nat :=
  (List.range 13).map fun c =>
    foldAndB ones ((List.range 13).map fun x =>
      let z := (c + 13 - x) % 13
      let covered := if z = x then ones else (covers.getD x []).getD z 0
      bvNot ones (getN slot x) ||| covered)

/-- Choose the least available color in each lane, avoiding the per-color conflict planes. -/
def choosePriorityPlanes (ones : Nat) : List Nat → List Nat → Nat → List Nat
  | [], _, _ => []
  | _, [], _ => []
  | a :: avs, bad :: bads, chosen =>
      let take := a &&& bvNot ones bad &&& bvNot ones chosen
      take :: choosePriorityPlanes ones avs bads (chosen ||| take)

/-- Nonempty-intersection matrix between large slots. -/
def slotInterMatrixPlanes (slots : List (List Nat)) : List (List Nat) :=
  slots.map fun a => slots.map fun b => interObject a b

/-- Sequential plane-wise reconstruction of the deterministic cyclic greedy color assignment.
The result is a one-hot color selector list for each slot. -/
def greedyAssignGo (ones : Nat) (avs inters : List (List Nat)) :
    Nat → List (List Nat) → List (List Nat)
  | 0, acc => acc
  | fuel+1, acc =>
      let si := acc.length
      let conflict := (List.range 13).map fun c =>
        foldOrB ((List.range si).map fun j =>
          ((inters.getD si []).getD j 0) &&& ((acc.getD j []).getD c 0))
      let chosen := choosePriorityPlanes ones (avs.getD si []) conflict 0
      greedyAssignGo ones avs inters fuel (acc ++ [chosen])

/-- Encode a one-hot color selector as four color bitplanes. -/
def oneHotColorPlanes (chosen : List Nat) : List Nat :=
  (List.range 4).map fun b =>
    foldOrB ((List.range 13).map fun c =>
      if c.testBit b then getN chosen c else 0)

/-- Reconstruct the certificate's deterministic greedy colors instead of storing them. -/
def greedyColorPlanes (ones : Nat) (slots : List (List Nat)) : List (List Nat) :=
  let covers := coverMatrixPlanes slots
  let avs := slots.map fun slot => availableColorPlanes ones covers slot
  let inters := slotInterMatrixPlanes slots
  (greedyAssignGo ones avs inters slots.length []).map oneHotColorPlanes

theorem length_greedyAssignGo (ones : Nat) (avs inters : List (List Nat)) :
    ∀ fuel acc, (greedyAssignGo ones avs inters fuel acc).length = acc.length + fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro acc
      rfl
  | succ fuel ih =>
      intro acc
      simp [greedyAssignGo, ih, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem length_greedyColorPlanes (ones : Nat) (slots : List (List Nat)) :
    (greedyColorPlanes ones slots).length = slots.length := by
  simp [greedyColorPlanes, length_greedyAssignGo]

/-- Raw-plane checker using reconstructed greedy colors. -/
def cyclicBigPlaneOKOfRawGreedy (ones : Nat) (rawSlots : List (List Nat)) (pd : List (List Nat)) : Bool :=
  let transSlots := applyPermMaskPlanes rawSlots (permSelectPlanes ones pd)
  permDigitsBadPlane ones pd == 0 &&
    cyclicBigPlaneOK ones transSlots (greedyColorPlanes ones transSlots)

end BitplaneCyclicColoringCompute
