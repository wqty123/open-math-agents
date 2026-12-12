import PermutationDigitReflection
import E19m.ReferenceLaneCoverageBridge
import E19m.ReferenceCertCore
import Mathlib.Tactic.FinCases

/-!
# Micro reference shard using lane-varying 4-bit permutation digits

This is an exact-orientation smoke test for the production mux shape.  The input/output
row tables are the same small nonidentity reference example as the one-hot matrix shard,
but the permutation evidence is supplied as four binary digit planes per input vertex.
-/

namespace E19ReferenceMicroShardDigits001

open E19Atomic E19AtomicMask E19PlaneGeometry E19PlanePermutationBridge
open E19PlaneCoverageReflection E19UnorderedFamilyImageBridge E19SIScanStepInterface E19ReferenceLaneCoverageBridge
open PermutationDigitReflection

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

/-- Four bitplanes per input vertex, lane-major low bits.  At lane 1 the permutation
swaps output labels 9 and 10; at every active lane it swaps 7 and 8. -/
def pdigsTable : List (List Nat) := [[0,0,0,0],[15,0,0,0],[0,15,0,0],[15,15,0,0],[0,0,15,0],[15,0,15,0],[0,15,15,0],[0,0,0,15],[15,15,15,0],[13,2,0,15],[2,13,0,15],[15,15,0,15],[0,0,15,15]]

def inp (i : Fin 11) (x : Fin 13) : Nat := (inpTable.getD i.val []).getD x.val 0
def out (i : Fin 11) (x : Fin 13) : Nat := (outTable.getD i.val []).getD x.val 0
def pdigs : List (List Nat) := pdigsTable

def peq4 (x y : Fin 13) : Nat := digitPermPlanes ones pdigs x y

theorem hvalid4_full : permDigitsValidPlane ones pdigs = ones := by
  decide

theorem hfwd_full (i : Fin 11) :
    coveredByPlane ones (mappedLines inp peq4 i) out = ones := by
  fin_cases i <;> decide

theorem hbwd_full (j : Fin 11) :
    coveredByPlane ones (out j) (mappedLines inp peq4) = ones := by
  fin_cases j <;> decide

noncomputable def laneEquiv4 (lane : Nat) (hones : ones.testBit lane = true) : Fin 13 ≃ Fin 13 :=
  digitEquivAt ones pdigs lane (by rw [hvalid4_full]; exact hones) hones

theorem lanePermPlanes4 (lane : Nat) (hones : ones.testBit lane = true) :
    PermPlanesAt peq4 lane (laneEquiv4 lane hones) :=
  permPlanesAt_digitPermPlanes ones pdigs lane hones
    (by rw [hvalid4_full]; exact hones)

theorem lane_reference_exact4 (lane : Nat) (hones : ones.testBit lane = true) :
    familyAt out lane = E19UnorderedFamilyImageBridge.img (laneEquiv4 lane hones) (familyAt inp lane) := by
  apply reference_family_eq_of_coverage_planes inp out peq4 ones lane hones
    (laneEquiv4 lane hones) (lanePermPlanes4 lane hones)
  · intro i
    rw [hfwd_full i]
    exact hones
  · intro j
    rw [hbwd_full j]
    exact hones

def CertifiedAt (lane : Nat) (F : Finset (Finset (Fin 13))) : Prop := F = familyAt out lane

theorem lane_scan_pass_to_certOrbit4 (lane : Nat) (hones : ones.testBit lane = true) :
    CertOrbitStream (CertifiedAt lane) (familyAt inp lane) := by
  refine ⟨familyAt out lane, rfl, laneEquiv4 lane hones, ?_⟩
  exact lane_reference_exact4 lane hones

#print axioms lane_scan_pass_to_certOrbit4

end E19ReferenceMicroShardDigits001
