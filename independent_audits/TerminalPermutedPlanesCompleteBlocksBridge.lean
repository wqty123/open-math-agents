import TerminalPermutedRowBridge
import TerminalPlanesCompleteBlocksBridge

namespace TerminalPermutedPlanesCompleteBlocksBridge

open PlaneRowKeyReflection TerminalPermutedRowBridge TerminalFixed89CompleteBlocksBridge TerminalCompleteBlocksReflection
open TerminalObjectColor TerminalBP E19TerminalColoringBridge E19AtomicMask E19Split
open E19ReferenceLaneCoverageBridge E19ReferenceLaneCoverageActiveBridge
open E19PlaneGeometry E19PlanePermutationBridge E19PlaneCoverageReflection E19UnorderedFamilyImageBridge

/-- Production-shaped terminal `RowOK` interface for externally permuted row planes.

`out` rows and `colors` are untrusted witness data validated by fixed89; `inp` is the
canonical/input row-plane family.  The permutation planes and bidirectional row coverage
identify their active families up to `e`, while `large` is bound directly to the canonical
input rows by gathered scalar masks. -/
theorem properColoring_completeBlocks_of_valid89pair_permuted_planes
    (inp out : Fin 11 → Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (colors : List (List Nat)) (large : List Nat) (full lane ones : Nat)
    (hvalid : valid89pair full (rowsOfLines11 out) colors = true)
    (hf : laneBit full lane = true)
    (hbig : ∀ A ∈ activeFamilyAt inp lane, A.card ≠ 2)
    (hones : ones.testBit lane = true)
    (e : Fin 13 ≃ Fin 13) (hperm : PermPlanesAt peq lane e)
    (hfwd : ∀ i : Fin 11,
      (coveredByPlane ones (mappedLines inp peq i) out).testBit lane = true)
    (hbwd : ∀ j : Fin 11,
      (coveredByPlane ones (out j) (mappedLines inp peq)).testBit lane = true)
    (hrows : large.toFinset = (activeRowMasksAt inp lane).toFinset) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have hterm := terminalCertificateColoring_activeFamilyAt_of_valid89pair_permuted_rows
    inp out peq colors full lane hvalid hf hbig hones e hperm hfwd hbwd
  have hfam : activeFamilyAt inp lane = large.toFinset.image (decode 13) := by
    rw [← keyFamily_activeRowMasksAt_eq_activeFamilyAt inp lane]
    unfold StateKeyFamilyReflection.keyFamily
    rw [← hrows]
  rw [hfam] at hterm
  exact properColoring_completeBlocks_of_terminalCertificate hterm

#print axioms TerminalPermutedPlanesCompleteBlocksBridge.properColoring_completeBlocks_of_valid89pair_permuted_planes

end TerminalPermutedPlanesCompleteBlocksBridge
