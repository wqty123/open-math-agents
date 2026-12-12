import TerminalPlanesCompleteBlocksBridge
import TerminalPermutedPlanesCompleteBlocksBridge
import E19m.Sat

namespace TerminalPlanesLargeMetaBridge

open PlaneRowKeyReflection TerminalPermutedRowBridge TerminalFixed89CompleteBlocksBridge TerminalCompleteBlocksReflection
open TerminalPlanesCompleteBlocksBridge TerminalPermutedPlanesCompleteBlocksBridge
open TerminalObjectColor TerminalBP E19TerminalColoringBridge E19AtomicMask E19Split
open E19ReferenceLaneCoverageBridge E19ReferenceLaneCoverageActiveBridge
open E19PlaneGeometry E19PlanePermutationBridge E19PlaneCoverageReflection E19UnorderedFamilyImageBridge

theorem popc13_eq_popc (m : Nat) : E19Split.popc13 m = E19Sat.popc m := rfl

/-- Canonical scalar-row metadata implies the active-plane row family has no card-2 rows.
This removes the need for a separate bitplane size reflection when `large` is already
validated as a 3..5-row list. -/
theorem hbig_activeFamilyAt_of_largeBasicOK
    (lines : Fin 11 → Fin 13 → Nat) (large : List Nat) (lane : Nat)
    (hmeta : largeBasicOK 13 large = true)
    (hrows : large.toFinset = (activeRowMasksAt lines lane).toFinset) :
    ∀ A ∈ activeFamilyAt lines lane, A.card ≠ 2 := by
  intro A hA
  rw [← keyFamily_activeRowMasksAt_eq_activeFamilyAt lines lane] at hA
  unfold StateKeyFamilyReflection.keyFamily at hA
  rw [← hrows] at hA
  rw [Finset.mem_image] at hA
  rcases hA with ⟨m,hm,rfl⟩
  have hmL : m ∈ large := List.mem_toFinset.mp hm
  have hz := (List.all_eq_true.mp hmeta) m hmL
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  rcases hz with ⟨⟨hbnd,h3⟩,h5⟩
  rw [E19Sat.card_decode, ← popc13_eq_popc]
  omega

/-- Direct row-planes endpoint strengthened by canonical scalar row metadata. -/
theorem properColoring_completeBlocks_of_valid89pair_planes_meta
    (lines : Fin 11 → Fin 13 → Nat) (colors : List (List Nat))
    (large : List Nat) (full lane : Nat)
    (hvalid : valid89pair full (rowsOfLines11 lines) colors = true)
    (hf : laneBit full lane = true)
    (hmeta : largeBasicOK 13 large = true)
    (hrows : large.toFinset = (activeRowMasksAt lines lane).toFinset) :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      B ∈ (completeBlocks 13 large).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  exact properColoring_completeBlocks_of_valid89pair_planes lines colors large full lane
    hvalid hf (hbig_activeFamilyAt_of_largeBasicOK lines large lane hmeta hrows) hrows

/-- Externally permuted row-planes endpoint strengthened by canonical scalar row metadata. -/
theorem properColoring_completeBlocks_of_valid89pair_permuted_planes_meta
    (inp out : Fin 11 → Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (colors : List (List Nat)) (large : List Nat) (full lane ones : Nat)
    (hvalid : valid89pair full (rowsOfLines11 out) colors = true)
    (hf : laneBit full lane = true)
    (hmeta : largeBasicOK 13 large = true)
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
  exact properColoring_completeBlocks_of_valid89pair_permuted_planes
    inp out peq colors large full lane ones hvalid hf
    (hbig_activeFamilyAt_of_largeBasicOK inp large lane hmeta hrows)
    hones e hperm hfwd hbwd hrows

#print axioms TerminalPlanesLargeMetaBridge.hbig_activeFamilyAt_of_largeBasicOK
#print axioms TerminalPlanesLargeMetaBridge.properColoring_completeBlocks_of_valid89pair_planes_meta
#print axioms TerminalPlanesLargeMetaBridge.properColoring_completeBlocks_of_valid89pair_permuted_planes_meta

end TerminalPlanesLargeMetaBridge
