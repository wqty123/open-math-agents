import DirectCyclicCertBridge
import BitplaneCyclicColoringCompute
import TerminalCertCompletionBridge

namespace PlaneCertifiedRow0
open BitplaneCyclicColoringCompute DirectCyclicCertBridge E19Atomic E19AtomicMask TerminalCertCompletionBridge

def full : Nat := 1
def rawBigPlanes : List (List Nat) := [[1,1,1,0,0,0,0,0,0,0,0,0,0],
[0,0,0,1,1,1,0,0,0,0,0,0,0],
[1,0,0,1,0,0,1,0,0,0,0,0,0],
[0,0,0,0,0,0,1,1,1,0,0,0,0],
[1,0,0,0,0,0,0,0,0,1,1,0,0],
[1,0,0,0,0,0,0,0,0,0,0,1,1],
[0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0]]
def permDigitPlanes : List (List Nat) := [[0,1,0,0],
[1,0,1,0],
[1,0,0,1],
[0,1,0,1],
[1,1,1,0],
[0,0,1,0],
[1,1,0,1],
[0,0,0,1],
[1,1,0,0],
[0,0,0,0],
[0,0,1,1],
[0,1,1,0],
[1,0,0,0]]
def colorPlanes : List (List Nat) := [[1,0,0,0],
[1,0,0,0],
[0,0,0,1],
[0,1,1,0],
[0,0,1,1],
[1,1,1,0],
[0,0,0,0],
[0,0,0,0],
[0,0,0,0],
[0,0,0,0],
[0,0,0,0]]

theorem planesOK : cyclicBigPlaneOKOfRaw full rawBigPlanes permDigitPlanes colorPlanes = true := by
  decide +kernel

def laneBlocks : List Nat := [548, 1168, 3076, 2312, 4101, 70]
def lanePacked : Nat := 247668769

/-- Concrete computational reflection for the one-lane prototype: the plane checker
is not merely consistent with the scalar direct certificate, it implies it. -/
theorem directOfPlanesOK :
    cyclicBigPlaneOKOfRaw full rawBigPlanes permDigitPlanes colorPlanes = true →
    directCyclicCertOK 13 laneBlocks lanePacked = true := by
  decide +kernel

theorem laneColored : Colored (laneBlocks.toFinset.image (decode 13)) :=
  colored_of_directCyclicCertOK (n:=13) (blocks:=laneBlocks) (packed:=lanePacked)
    (by decide) (by decide) (directOfPlanesOK planesOK)

theorem laneCompleteBlocks_properColoring :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (E19Split.completeBlocks 13 laneBlocks).toFinset.image (decode 13) →
      B ∈ (E19Split.completeBlocks 13 laneBlocks).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_colored_largeFamily (large:=laneBlocks) (by decide) laneColored

def row0blocks : List Nat := [7,56,73,448,1537,6145]
def row0perm : Nat := 1382608670968587426

theorem laneBlocks_eq_applyRow0 :
    laneBlocks = row0blocks.map (applyMaskPos 13 row0perm) := by
  decide +kernel

theorem row0permOK : permOK 13 row0perm = true := by
  decide +kernel

theorem row0_colored_original : Colored (row0blocks.toFinset.image (decode 13)) := by
  have hc : Colored ((row0blocks.map (applyMaskPos 13 row0perm)).toFinset.image (decode 13)) := by
    rw [← laneBlocks_eq_applyRow0]
    exact laneColored
  rw [image_relabel (n:=13) (w:=row0perm) (by omega) row0permOK row0blocks] at hc
  exact colored_of_image (posEquiv (n:=13) (w:=row0perm) (by omega) row0permOK) _ hc

theorem row0CompleteBlocks_properColoring :
    ∃ c : Finset (Fin 13) → Fin 13, ∀ A B,
      A ∈ (E19Split.completeBlocks 13 row0blocks).toFinset.image (decode 13) →
      B ∈ (E19Split.completeBlocks 13 row0blocks).toFinset.image (decode 13) →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B :=
  proper_coloring_completeBlocks_of_colored_largeFamily (large:=row0blocks) (by decide) row0_colored_original

#print axioms row0CompleteBlocks_properColoring

#print axioms laneCompleteBlocks_properColoring
end PlaneCertifiedRow0
