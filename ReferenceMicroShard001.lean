import E19m.ReferenceLaneCoverageBridge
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

def w0 : Nat := 0xc5a927418a418820
theorem hw0 : permOK 13 w0 = true := by decide
noncomputable def e0 : Fin 13 ≃ Fin 13 := posEquiv (by decide : 0 < 13) hw0
def w1 : Nat := 0xc5a547418a418820
theorem hw1 : permOK 13 w1 = true := by decide
noncomputable def e1 : Fin 13 ≃ Fin 13 := posEquiv (by decide : 0 < 13) hw1
def w2 : Nat := 0xc5a927418a418820
theorem hw2 : permOK 13 w2 = true := by decide
noncomputable def e2 : Fin 13 ≃ Fin 13 := posEquiv (by decide : 0 < 13) hw2
def w3 : Nat := 0xc5a927418a418820
theorem hw3 : permOK 13 w3 = true := by decide
noncomputable def e3 : Fin 13 ≃ Fin 13 := posEquiv (by decide : 0 < 13) hw3

theorem hfwd_full (i : Fin 11) :
    coveredByPlane ones (mappedLines inp peq i) out = ones := by
  fin_cases i <;> rfl

theorem hbwd_full (j : Fin 11) :
    coveredByPlane ones (out j) (mappedLines inp peq) = ones := by
  fin_cases j <;> rfl

theorem hones0 : ones.testBit 0 = true := by decide
theorem hpermplanes0 : PermPlanesAt peq 0 e0 := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem lane0_reference_exact :
    familyAt out 0 = E19UnorderedFamilyImageBridge.img e0 (familyAt inp 0) := by
  apply reference_family_eq_of_coverage_planes inp out peq ones 0 hones0 e0 hpermplanes0
  · intro i
    rw [hfwd_full i]
    exact hones0
  · intro j
    rw [hbwd_full j]
    exact hones0

def Certified0 (F : Finset (Finset (Fin 13))) : Prop := F = familyAt out 0

theorem lane0_scan_pass_to_certOrbit :
    CertOrbitStream Certified0 (familyAt inp 0) := by
  refine ⟨familyAt out 0, rfl, e0, ?_⟩
  change familyAt out 0 = E19UnorderedFamilyImageBridge.img e0 (familyAt inp 0)
  exact lane0_reference_exact

theorem hones1 : ones.testBit 1 = true := by decide
theorem hpermplanes1 : PermPlanesAt peq 1 e1 := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem lane1_reference_exact :
    familyAt out 1 = E19UnorderedFamilyImageBridge.img e1 (familyAt inp 1) := by
  apply reference_family_eq_of_coverage_planes inp out peq ones 1 hones1 e1 hpermplanes1
  · intro i
    rw [hfwd_full i]
    exact hones1
  · intro j
    rw [hbwd_full j]
    exact hones1

def Certified1 (F : Finset (Finset (Fin 13))) : Prop := F = familyAt out 1

theorem lane1_scan_pass_to_certOrbit :
    CertOrbitStream Certified1 (familyAt inp 1) := by
  refine ⟨familyAt out 1, rfl, e1, ?_⟩
  change familyAt out 1 = E19UnorderedFamilyImageBridge.img e1 (familyAt inp 1)
  exact lane1_reference_exact

theorem hones2 : ones.testBit 2 = true := by decide
theorem hpermplanes2 : PermPlanesAt peq 2 e2 := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem lane2_reference_exact :
    familyAt out 2 = E19UnorderedFamilyImageBridge.img e2 (familyAt inp 2) := by
  apply reference_family_eq_of_coverage_planes inp out peq ones 2 hones2 e2 hpermplanes2
  · intro i
    rw [hfwd_full i]
    exact hones2
  · intro j
    rw [hbwd_full j]
    exact hones2

def Certified2 (F : Finset (Finset (Fin 13))) : Prop := F = familyAt out 2

theorem lane2_scan_pass_to_certOrbit :
    CertOrbitStream Certified2 (familyAt inp 2) := by
  refine ⟨familyAt out 2, rfl, e2, ?_⟩
  change familyAt out 2 = E19UnorderedFamilyImageBridge.img e2 (familyAt inp 2)
  exact lane2_reference_exact

theorem hones3 : ones.testBit 3 = true := by decide
theorem hpermplanes3 : PermPlanesAt peq 3 e3 := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

theorem lane3_reference_exact :
    familyAt out 3 = E19UnorderedFamilyImageBridge.img e3 (familyAt inp 3) := by
  apply reference_family_eq_of_coverage_planes inp out peq ones 3 hones3 e3 hpermplanes3
  · intro i
    rw [hfwd_full i]
    exact hones3
  · intro j
    rw [hbwd_full j]
    exact hones3

def Certified3 (F : Finset (Finset (Fin 13))) : Prop := F = familyAt out 3

theorem lane3_scan_pass_to_certOrbit :
    CertOrbitStream Certified3 (familyAt inp 3) := by
  refine ⟨familyAt out 3, rfl, e3, ?_⟩
  change familyAt out 3 = E19UnorderedFamilyImageBridge.img e3 (familyAt inp 3)
  exact lane3_reference_exact

#print axioms lane0_scan_pass_to_certOrbit
#print axioms lane1_scan_pass_to_certOrbit
#print axioms lane2_scan_pass_to_certOrbit
#print axioms lane3_scan_pass_to_certOrbit

end E19ReferenceMicroShard001