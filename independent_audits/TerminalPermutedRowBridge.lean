import ReferenceLaneCoverageActiveBridge
import TerminalObjectColorReflection
import E19m.AnchoredReachability

/-!
# Terminal coloring through permuted fixed11 row planes

This module connects the fixed89 explicit validator on externally permuted row planes
back to the canonical/unpermuted row family.  The permutation planes and forward/backward
row-coverage bits are validated computationally; the theorem only reflects the resulting
lane-local family equality.
-/

namespace TerminalPermutedRowBridge

open TerminalObjectColor TerminalBP E19PlaneGeometry E19PlanePermutationBridge
open E19PlaneCoverageReflection E19UnorderedFamilyImageBridge
open E19ReferenceLaneCoverageBridge E19ReferenceLaneCoverageActiveBridge
open E19TerminalColoringBridge

/-- Pack fixed11 row bitplanes as the list-of-row-plane-lists format used by the
fixed89 validator. -/
def rowsOfLines11 (lines : Fin 11 → Fin 13 → Nat) : List (List Nat) :=
  List.ofFn fun i => List.ofFn fun x => lines i x

theorem rowAt_rowsOfLines11 (lines : Fin 11 → Fin 13 → Nat) (i : Nat) (hi : i < 11) :
    rowAt (rowsOfLines11 lines) i = List.ofFn fun x => lines ⟨i,hi⟩ x := by
  unfold rowAt rowsOfLines11
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  rw [List.getElem_ofFn]

theorem planeAt_ofFn13 (f : Fin 13 → Nat) (x : Fin 13) :
    planeAt (List.ofFn f) x.val = f x := by
  unfold planeAt
  rw [List.getElem?_eq_getElem (by simp)]
  rw [List.getElem_ofFn]
  simp

theorem rowSetAt_rowsOfLines11 (lines : Fin 11 → Fin 13 → Nat) (i lane : Nat) (hi : i < 11) :
    rowSetAt (rowsOfLines11 lines) i lane = planeSet (lines ⟨i,hi⟩) lane := by
  ext x
  unfold rowSetAt planeSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [rowAt_rowsOfLines11 lines i hi]
  unfold laneBit
  rw [planeAt_ofFn13 (fun y => lines ⟨i,hi⟩ y) x]

theorem rowFamily11_rowsOfLines11_eq_familyAt (lines : Fin 11 → Fin 13 → Nat) (lane : Nat) :
    rowFamily11 (rowsOfLines11 lines) lane = familyAt lines lane := by
  unfold rowFamily11 familyAt
  apply Finset.image_congr
  intro i _hi
  exact rowSetAt_rowsOfLines11 lines i.val lane i.isLt

theorem erase_rowFamily11_rowsOfLines11 (lines : Fin 11 → Fin 13 → Nat) (lane : Nat) :
    (rowFamily11 (rowsOfLines11 lines) lane).erase ∅ = activeFamilyAt lines lane := by
  rw [rowFamily11_rowsOfLines11_eq_familyAt]
  rfl

theorem shape_rowsOfLines11 (lines : Fin 11 → Fin 13 → Nat) :
    ∀ i < 11, (rowAt (rowsOfLines11 lines) i).length = 13 := by
  intro i hi
  rw [rowAt_rowsOfLines11 lines i hi]
  simp

/-- Fixed89 validation of permuted rows yields terminal coloring of the canonical input
family, provided permutation planes and bidirectional row coverage validate the exact
lane-local row-family image.  This is the production bridge for externally prepermuted
allrows shards. -/
theorem terminalCertificateColoring_activeFamilyAt_of_valid89pair_permuted_rows
    (inp out : Fin 11 → Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (colors : List (List Nat)) (full lane ones : Nat)
    (hvalid : valid89pair full (rowsOfLines11 out) colors = true)
    (hf : laneBit full lane = true)
    (hbig : ∀ A ∈ activeFamilyAt inp lane, A.card ≠ 2)
    (hones : ones.testBit lane = true)
    (e : Fin 13 ≃ Fin 13) (hperm : PermPlanesAt peq lane e)
    (hfwd : ∀ i : Fin 11,
      (coveredByPlane ones (mappedLines inp peq i) out).testBit lane = true)
    (hbwd : ∀ j : Fin 11,
      (coveredByPlane ones (out j) (mappedLines inp peq)).testBit lane = true) :
    TerminalCertificateColoring (activeFamilyAt inp lane) := by
  have href := active_reference_family_eq_of_coverage_planes inp out peq ones lane hones e hperm hfwd hbwd
  have hbigout : ∀ A ∈ activeFamilyAt out lane, A.card ≠ 2 := by
    intro A hA
    rw [href] at hA
    unfold img at hA
    rw [Finset.mem_image] at hA
    obtain ⟨B,hB,rfl⟩ := hA
    rw [Finset.card_map]
    exact hbig B hB
  have hbigrows : ∀ A ∈ (rowFamily11 (rowsOfLines11 out) lane).erase ∅, A.card ≠ 2 := by
    rw [erase_rowFamily11_rowsOfLines11]
    exact hbigout
  have htermout :=
    terminalCertificateColoring_of_valid89pair_rowFamily hvalid hf
      (shape_rowsOfLines11 out) hbigrows
  rw [erase_rowFamily11_rowsOfLines11] at htermout
  rw [href] at htermout
  exact AnchoredInduction.transport_colored_state (activeFamilyAt inp lane) e htermout

#print axioms terminalCertificateColoring_activeFamilyAt_of_valid89pair_permuted_rows

end TerminalPermutedRowBridge
