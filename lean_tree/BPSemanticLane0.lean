import BitplaneFixedColoringReflection

set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace BPSemanticLane0

open BitplaneFixedColoringReflection E19Split E19AtomicMask BitplaneCompare4

def width0 : Nat := 1
def ones0 : Nat := 1
def large0 : List Nat := [0x7,0x38,0xc1,0x308,0x411,0x809]
def packedFixed0 : Nat := 0x5260414850a1b90c30b2037426c1b20a17906070024007b86a3594c90a8c57b6108007b00a000000000933602

def bigPlanes0 : List (List Nat) := [[1,1,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,1,1,0,0,0,0,0,0,0],[1,0,0,0,0,0,1,1,0,0,0,0,0],[0,0,0,1,0,0,0,0,1,1,0,0,0],[1,0,0,0,1,0,0,0,0,0,1,0,0],[1,0,0,1,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0]]

def colorPlanes0 : List (List Nat) := [[0,1,0,0],[0,0,0,0],[0,1,1,0],[1,1,0,0],[1,1,0,0],[1,0,0,1],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,1,0,1],[0,0,0,0],[0,0,0,0],[1,1,0,1],[1,1,1,0],[0,0,0,0],[0,0,0,0],[0,0,0,1],[0,0,0,0],[1,0,0,0],[0,1,1,0],[1,1,0,1],[1,1,1,0],[1,0,1,0],[0,0,1,1],[0,0,0,1],[0,1,0,1],[0,0,0,0],[1,0,0,1],[0,0,1,1],[0,0,1,0],[1,0,0,1],[1,0,1,0],[1,1,0,0],[0,1,0,1],[0,1,1,0],[0,0,0,1],[1,1,0,1],[1,1,1,0],[0,0,0,0],[0,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,0],[0,0,0,0],[1,1,1,0],[0,0,0,0],[0,1,1,0],[0,0,0,0],[1,0,0,1],[1,1,1,0],[1,0,0,0],[0,1,0,1],[0,0,0,0],[0,1,0,0],[1,1,0,1],[1,0,0,0],[0,0,1,1],[0,1,1,0],[0,1,0,0],[0,0,1,0],[1,1,1,0],[1,1,0,0],[0,0,0,0],[0,1,0,0],[1,1,0,1],[0,0,0,0],[1,1,0,0],[0,0,1,1],[0,0,0,0],[1,0,0,1],[1,1,0,1],[1,0,0,0],[0,1,0,1],[0,0,0,0],[1,0,1,0],[0,0,0,1],[0,0,1,0],[1,0,0,0],[0,0,1,0],[0,0,0,0],[0,1,1,0],[0,1,0,0],[1,0,1,0]]

def objs0 : List (List Nat) := fixedObjectPlanes ones0 bigPlanes0

theorem coll0 : pairwiseCollisionPlane (fullMask width0) objs0 colorPlanes0 = 0 := by
  decide +kernel

theorem bad0 : invalidColorsPlane (fullMask width0) colorPlanes0 = 0 := by
  decide +kernel

theorem objlen0 : objs0.length = (fixedCompletionSlots large0).length := by
  decide +kernel

theorem colorlen0 : colorPlanes0.length = (fixedCompletionSlots large0).length := by
  decide +kernel

theorem maskalign0 : maskLaneAlignmentOK objs0 (fixedCompletionSlots large0) 0 = true := by
  decide +kernel

theorem coloralign0 : colorLaneAlignmentOK colorPlanes0 packedFixed0 (fixedCompletionSlots large0).length 0 = true := by
  decide +kernel

theorem row0_properColoring :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_bitplane_fixed_zero
    (width := width0) (lane := 0) (by decide)
    objs0 colorPlanes0 large0 packedFixed0
    coll0 bad0 objlen0 colorlen0 maskalign0 coloralign0

#print axioms row0_properColoring

end BPSemanticLane0
