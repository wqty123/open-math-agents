import PlaneRowKeyReflection
import TerminalPermutedRowBridge
import TerminalFixed89CompleteBlocksBridge

namespace TerminalPlanesCompleteBlocksBridge

open PlaneRowKeyReflection TerminalPermutedRowBridge TerminalFixed89CompleteBlocksBridge
open TerminalObjectColor TerminalBP E19TerminalColoringBridge E19AtomicMask E19Split
open E19ReferenceLaneCoverageActiveBridge

/-- Production-shaped terminal `RowOK` interface for direct row planes.

The scalar `large` row list is only an untrusted canonical-row witness.  The trusted
binding is the kernel-provable equality of its mask set with the masks gathered from
the lane's row planes.  No row-slot order, duplicate, or zero-padding correctness is
trusted: all are absorbed by `toFinset` and `erase ∅`. -/
theorem properColoring_completeBlocks_of_valid89pair_planes
    (lines : Fin 11 → Fin 13 → Nat) (colors : List (List Nat))
    (large : List Nat) (full lane : Nat)
    (hvalid : valid89pair full (rowsOfLines11 lines) colors = true)
    (hf : laneBit full lane = true)
    (hbig : ∀ A ∈ activeFamilyAt lines lane, A.card ≠ 2)
    (hrows : large.toFinset = (activeRowMasksAt lines lane).toFinset) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have hbigr : ∀ A ∈ (rowFamily11 (rowsOfLines11 lines) lane).erase ∅, A.card ≠ 2 := by
    rw [erase_rowFamily11_rowsOfLines11]
    exact hbig
  have hfam : (rowFamily11 (rowsOfLines11 lines) lane).erase ∅ =
      large.toFinset.image (decode 13) := by
    rw [erase_rowFamily11_rowsOfLines11]
    rw [← keyFamily_activeRowMasksAt_eq_activeFamilyAt lines lane]
    unfold StateKeyFamilyReflection.keyFamily
    rw [← hrows]
  exact properColoring_completeBlocks_of_valid89pair_rowFamily
    hvalid hf (shape_rowsOfLines11 lines) hbigr hfam

#print axioms TerminalPlanesCompleteBlocksBridge.properColoring_completeBlocks_of_valid89pair_planes

end TerminalPlanesCompleteBlocksBridge
