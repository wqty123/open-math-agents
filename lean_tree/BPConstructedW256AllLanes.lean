import BitplaneFixedColoringReflection

set_option maxRecDepth 10000000
set_option maxHeartbeats 8000000

namespace BPConstructedLane0W256

open BitplaneFixedColoringReflection E19Split E19AtomicMask BitplaneCompare4

def width0 : Nat := 256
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

theorem rowSemantic_0 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 0) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_1 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 1) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_2 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 2) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_3 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 3) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_4 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 4) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_5 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 5) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_6 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 6) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_7 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 7) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_8 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 8) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_9 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 9) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_10 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 10) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_11 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 11) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_12 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 12) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_13 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 13) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_14 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 14) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_15 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 15) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_16 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 16) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_17 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 17) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_18 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 18) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_19 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 19) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_20 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 20) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_21 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 21) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_22 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 22) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_23 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 23) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_24 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 24) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_25 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 25) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_26 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 26) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_27 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 27) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_28 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 28) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_29 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 29) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_30 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 30) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_31 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 31) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_32 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 32) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_33 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 33) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_34 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 34) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_35 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 35) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_36 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 36) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_37 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 37) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_38 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 38) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_39 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 39) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_40 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 40) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_41 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 41) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_42 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 42) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_43 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 43) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_44 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 44) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_45 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 45) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_46 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 46) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_47 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 47) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_48 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 48) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_49 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 49) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_50 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 50) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_51 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 51) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_52 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 52) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_53 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 53) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_54 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 54) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_55 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 55) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_56 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 56) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_57 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 57) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_58 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 58) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_59 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 59) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_60 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 60) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_61 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 61) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_62 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 62) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_63 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 63) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_64 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 64) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_65 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 65) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_66 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 66) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_67 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 67) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_68 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 68) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_69 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 69) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_70 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 70) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_71 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 71) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_72 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 72) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_73 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 73) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_74 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 74) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_75 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 75) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_76 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 76) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_77 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 77) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_78 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 78) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_79 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 79) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_80 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 80) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_81 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 81) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_82 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 82) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_83 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 83) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_84 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 84) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_85 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 85) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_86 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 86) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_87 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 87) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_88 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 88) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_89 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 89) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_90 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 90) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_91 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 91) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_92 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 92) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_93 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 93) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_94 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 94) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_95 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 95) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_96 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 96) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_97 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 97) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_98 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 98) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_99 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 99) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_100 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 100) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_101 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 101) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_102 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 102) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_103 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 103) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_104 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 104) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_105 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 105) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_106 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 106) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_107 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 107) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_108 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 108) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_109 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 109) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_110 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 110) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_111 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 111) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_112 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 112) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_113 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 113) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_114 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 114) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_115 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 115) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_116 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 116) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_117 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 117) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_118 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 118) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_119 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 119) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_120 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 120) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_121 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 121) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_122 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 122) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_123 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 123) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_124 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 124) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_125 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 125) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_126 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 126) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_127 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 127) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_128 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 128) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_129 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 129) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_130 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 130) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_131 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 131) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_132 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 132) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_133 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 133) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_134 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 134) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_135 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 135) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_136 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 136) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_137 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 137) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_138 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 138) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_139 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 139) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_140 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 140) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_141 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 141) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_142 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 142) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_143 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 143) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_144 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 144) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_145 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 145) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_146 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 146) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_147 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 147) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_148 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 148) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_149 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 149) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_150 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 150) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_151 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 151) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_152 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 152) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_153 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 153) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_154 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 154) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_155 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 155) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_156 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 156) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_157 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 157) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_158 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 158) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_159 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 159) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_160 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 160) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_161 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 161) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_162 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 162) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_163 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 163) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_164 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 164) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_165 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 165) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_166 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 166) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_167 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 167) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_168 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 168) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_169 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 169) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_170 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 170) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_171 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 171) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_172 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 172) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_173 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 173) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_174 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 174) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_175 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 175) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_176 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 176) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_177 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 177) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_178 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 178) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_179 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 179) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_180 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 180) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_181 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 181) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_182 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 182) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_183 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 183) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_184 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 184) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_185 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 185) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_186 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 186) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_187 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 187) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_188 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 188) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_189 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 189) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_190 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 190) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_191 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 191) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_192 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 192) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_193 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 193) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_194 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 194) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_195 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 195) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_196 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 196) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_197 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 197) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_198 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 198) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_199 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 199) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_200 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 200) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_201 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 201) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_202 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 202) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_203 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 203) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_204 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 204) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_205 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 205) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_206 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 206) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_207 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 207) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_208 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 208) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_209 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 209) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_210 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 210) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_211 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 211) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_212 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 212) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_213 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 213) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_214 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 214) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_215 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 215) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_216 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 216) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_217 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 217) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_218 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 218) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_219 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 219) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_220 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 220) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_221 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 221) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_222 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 222) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_223 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 223) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_224 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 224) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_225 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 225) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_226 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 226) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_227 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 227) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_228 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 228) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_229 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 229) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_230 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 230) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_231 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 231) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_232 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 232) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_233 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 233) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_234 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 234) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_235 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 235) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_236 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 236) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_237 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 237) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_238 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 238) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_239 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 239) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_240 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 240) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_241 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 241) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_242 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 242) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_243 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 243) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_244 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 244) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_245 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 245) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_246 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 246) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_247 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 247) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_248 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 248) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_249 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 249) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_250 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 250) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_251 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 251) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_252 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 252) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_253 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 253) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_254 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 254) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

theorem rowSemantic_255 :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large0).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_constructed_planes
    (width := width0) (lane := 255) (by decide)
    large0 packedFixed0 coll0 bad0 bound0

#print axioms rowSemantic_0

end BPConstructedLane0W256
