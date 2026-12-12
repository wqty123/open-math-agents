import BitplaneFixedColoringReflection

set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace BPConstructedLane0W4096

open BitplaneFixedColoringReflection E19Split E19AtomicMask BitplaneCompare4

def width0 : Nat := 4096
def large0 : List Nat := [0x7,0x38,0xc1,0x308,0x411,0x809]
def packedFixed0 : Nat := 0x5260414850a1b90c30b2037426c1b20a17906070024007b86a3594c90a8c57b6108007b00a000000000933602
def masks0 : List Nat := fixedCompletionSlots large0
def objs0 : List (List Nat) := objectPlanesOfMasks width0 masks0
def colors0 : List (List Nat) := colorPlanesOfPacked width0 masks0.length packedFixed0

theorem coll0 : pairwiseCollisionPlane (fullMask width0) objs0 colors0 = 0 := by
  decide +kernel

theorem bad0 : invalidColorsPlane (fullMask width0) colors0 = 0 := by
  decide +kernel

theorem bound0 : masks0.all (fun m => decide (m < 8192)) = true := by
  decide +kernel

theorem row0_properColoring :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 0) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

#print axioms row0_properColoring

end BPConstructedLane0W4096
