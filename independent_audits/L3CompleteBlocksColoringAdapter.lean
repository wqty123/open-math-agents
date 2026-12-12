import ExactH4CompletionReconstruction
import L3ColoringOrbitAdapter

/-!
Bridge from existing computational `completeBlocks` coloring conclusions to the exact
endpoint object set.
-/

namespace L3CompleteBlocksColoringAdapter

open E19Atomic E19AtomicMask E19Split
open ExactH4CompletionReconstruction L3ColoringOrbitAdapter

abbrev Fam13 := Finset (Finset (Fin 13))

/-- Decoded computational completion objects are exactly endpoint coloring objects. -/
theorem completeBlocksImage_eq_colorObjects (R : Fam13) :
    (completeBlocks 13 (R.toList.map encode)).toFinset.image (decode 13) =
      colorObjects R := by
  unfold completeBlocks colorObjects implicitPairs
  rw [image_decode_toFinset_append, image_decode_largeMasks,
    image_decode_implicitPairBlocks_largeMasks]
  congr 1

/-- Any existing proper-coloring theorem over decoded `completeBlocks` immediately supplies
the endpoint-shaped representative coloring predicate. -/
theorem properColoring13_of_completeBlocks
    {R : Fam13}
    (h : ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 (R.toList.map encode)).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 (R.toList.map encode)).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B) :
    ProperColoring13 R := by
  rw [completeBlocksImage_eq_colorObjects] at h
  exact h

#print axioms completeBlocksImage_eq_colorObjects
#print axioms properColoring13_of_completeBlocks

end L3CompleteBlocksColoringAdapter
