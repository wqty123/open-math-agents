import E19m.PlaneGeometryBridge
import E19m.PlanePermutationBridge
import E19m.PlaneCoverageReflection
import E19m.UnorderedFamilyImageBridge
import Mathlib.Data.Nat.Bitwise

-- Local copies are small standalone modules while the exact artifact layout is still changing.
namespace E19ReferenceLaneCoverageBridge

open E19PlaneGeometry
open E19PlanePermutationBridge
open E19PlaneCoverageReflection
open E19UnorderedFamilyImageBridge

/-- The mapped line planes for one indexed input family. -/
def mappedLines {n : ℕ} (inp : Fin n → Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (i : Fin n) : Fin 13 → Nat :=
  fun y => imageLinePlane (inp i) peq y

/-- Exact lane-level reference-edge reflection.  If permutation planes are correct and
both directions of unordered line-coverage bits hold at this lane, then the decoded
expected family is exactly the forward permutation image of the decoded insertion/input
family. -/
theorem reference_family_eq_of_coverage_planes {n : ℕ}
    (inp out : Fin n → Fin 13 → Nat) (peq : Fin 13 → Fin 13 → Nat)
    (ones lane : Nat) (hones : ones.testBit lane = true)
    (e : Fin 13 ≃ Fin 13) (hperm : PermPlanesAt peq lane e)
    (hfwd : ∀ i : Fin n,
      (coveredByPlane ones (mappedLines inp peq i) out).testBit lane = true)
    (hbwd : ∀ j : Fin n,
      (coveredByPlane ones (out j) (mappedLines inp peq)).testBit lane = true) :
    familyAt out lane = E19UnorderedFamilyImageBridge.img e (familyAt inp lane) := by
  apply familyAt_eq_img_of_bcover inp out lane e
  · intro i
    obtain ⟨j,hj⟩ := (coveredByPlane_correct ones (mappedLines inp peq i) out lane hones).mp (hfwd i)
    refine ⟨j, ?_⟩
    exact hj.symm.trans (planeSet_imageLinePlane_eq (inp i) peq lane e hperm)
  · intro j
    obtain ⟨i,hi⟩ := (coveredByPlane_correct ones (out j) (mappedLines inp peq) lane hones).mp (hbwd j)
    refine ⟨i, ?_⟩
    exact hi.trans (planeSet_imageLinePlane_eq (inp i) peq lane e hperm)

#print axioms reference_family_eq_of_coverage_planes

end E19ReferenceLaneCoverageBridge
