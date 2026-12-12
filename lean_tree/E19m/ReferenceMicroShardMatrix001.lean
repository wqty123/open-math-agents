import E19m.ReferenceLaneCoverageBridge
import E19m.PermutationMatrixCore
import E19m.ReferenceCertCore
import Mathlib.Tactic.FinCases

namespace E19ReferenceMicroShard001

open E19Atomic E19AtomicMask E19PlaneGeometry E19PlanePermutationBridge
open E19PlaneCoverageReflection E19UnorderedFamilyImageBridge E19SIScanStepInterface E19ReferenceLaneCoverageBridge

def ones : Nat := 15
def inpTable : List (List Nat) := [[15,15,15,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,15,15,15,0,0,0,0,0,0,0],
  [15,0,0,0,0,15,15,0,0,0,0,0,0],
  [15,0,0,15,0,0,0,15,0,0,0,0,0],
  [0,0,0,0,0,0,15,15,15,0,0,0,0],
  [1,14,0,0,4,0,8,2,0,15,1,0,0],
  [4,3,8,1,8,0,0,0,2,4,14,1,0],
  [10,1,0,4,0,1,4,0,0,10,10,4,1],
  [0,12,0,2,1,0,2,0,0,1,12,14,1],
  [5,2,0,8,2,0,0,0,0,0,0,13,15],
  [15,0,0,0,15,0,0,0,15,0,0,0,0]]
def outTable : List (List Nat) := [[15,15,15,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,15,15,15,0,0,0,0,0,0,0],
  [15,0,0,0,0,15,15,0,0,0,0,0,0],
  [15,0,0,0,15,0,0,15,0,0,0,0,0],
  [15,0,0,15,0,0,0,0,15,0,0,0,0],
  [0,0,0,0,0,0,15,15,15,0,0,0,0],
  [1,14,0,0,4,0,8,2,0,15,1,0,0],
  [4,3,8,1,8,0,0,0,2,4,14,1,0],
  [10,1,0,4,0,1,4,0,0,10,10,4,1],
  [0,12,0,2,1,0,2,0,0,1,12,14,1],
  [5,2,0,8,2,0,0,0,0,0,0,13,15]]
def peqTable : List (List Nat) := [[15,0,0,0,0,0,0,0,0,0,0,0,0],
  [0,15,0,0,0,0,0,0,0,0,0,0,0],
  [0,0,15,0,0,0,0,0,0,0,0,0,0],
  [0,0,0,15,0,0,0,0,0,0,0,0,0],
  [0,0,0,0,15,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,15,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,15,0,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,15,0,0,0,0],
  [0,0,0,0,0,0,0,15,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,13,2,0,0],
  [0,0,0,0,0,0,0,0,0,2,13,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,15,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,15]]

def inp (i : Fin 11) (x : Fin 13) : Nat := (inpTable.getD i.val []).getD x.val 0
def out (i : Fin 11) (x : Fin 13) : Nat := (outTable.getD i.val []).getD x.val 0
def peq (x y : Fin 13) : Nat := (peqTable.getD x.val []).getD y.val 0

open E19PermutationMatrixCore

theorem hfwd_full (i : Fin 11) :
    coveredByPlane ones (mappedLines inp peq i) out = ones := by
  fin_cases i <;> rfl

theorem hbwd_full (j : Fin 11) :
    coveredByPlane ones (out j) (mappedLines inp peq) = ones := by
  fin_cases j <;> rfl


theorem hrowcov : rowCoveredPlanes peq ones := by
  intro x
  fin_cases x <;> rfl

theorem hrowdis : rowDisjointPlanes peq := by
  intro x y z hne
  fin_cases x <;> fin_cases y <;> fin_cases z <;> first | contradiction | decide

theorem hcoldis : columnDisjointPlanes peq := by
  intro y x z hne
  fin_cases y <;> fin_cases x <;> fin_cases z <;> first | contradiction | decide

theorem hfacts (lane : Nat) (hones : ones.testBit lane = true) :
    PermutationMatrixFactsAt peq lane :=
  matrixFactsAt_of_planes peq ones lane hones hrowcov hrowdis hcoldis

noncomputable def laneEquiv (lane : Nat) (hones : ones.testBit lane = true) : Fin 13 ≃ Fin 13 :=
  equivOfMatrixAt peq lane (hfacts lane hones)

theorem lanePermPlanes (lane : Nat) (hones : ones.testBit lane = true) :
    PermPlanesAt peq lane (laneEquiv lane hones) :=
  equivOfMatrixAt_correct peq lane (hfacts lane hones)

theorem lane_reference_exact (lane : Nat) (hones : ones.testBit lane = true) :
    familyAt out lane = E19UnorderedFamilyImageBridge.img (laneEquiv lane hones) (familyAt inp lane) := by
  apply reference_family_eq_of_coverage_planes inp out peq ones lane hones
    (laneEquiv lane hones) (lanePermPlanes lane hones)
  · intro i
    rw [hfwd_full i]
    exact hones
  · intro j
    rw [hbwd_full j]
    exact hones

def CertifiedAt (lane : Nat) (F : Finset (Finset (Fin 13))) : Prop := F = familyAt out lane

theorem lane_scan_pass_to_certOrbit (lane : Nat) (hones : ones.testBit lane = true) :
    CertOrbitStream (CertifiedAt lane) (familyAt inp lane) := by
  refine ⟨familyAt out lane, rfl, laneEquiv lane hones, ?_⟩
  exact lane_reference_exact lane hones

#print axioms lane_scan_pass_to_certOrbit

end E19ReferenceMicroShard001
