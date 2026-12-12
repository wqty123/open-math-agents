import E19m.FamilyInsertCoverageBridge
import E19m.PlaneCoverageReflection

open E19PlaneGeometry
open E19PlaneCoverageReflection
open E19FamilyInsertCoverageBridge

namespace E19DefinitionEdgePlaneBridge

/-- Backward coverage for a definition edge: a child row is either one of the parent rows
or the newly inserted candidate line. -/
def coveredByParentOrCandidatePlane (ones : Nat) (a : Fin 13 → Nat) {n : ℕ}
    (inp : Fin n → Fin 13 → Nat) (cand : Fin 13 → Nat) : Nat :=
  Nat.lor (coveredByPlane ones a inp) (lineEqPlane ones a cand)

theorem coveredByParentOrCandidatePlane_correct (ones : Nat) (a : Fin 13 → Nat) {n : ℕ}
    (inp : Fin n → Fin 13 → Nat) (cand : Fin 13 → Nat)
    (lane : Nat) (hones : ones.testBit lane = true) :
    (coveredByParentOrCandidatePlane ones a inp cand).testBit lane = true ↔
      (∃ i : Fin n, planeSet a lane = planeSet (inp i) lane) ∨
        planeSet a lane = planeSet cand lane := by
  unfold coveredByParentOrCandidatePlane
  change (((coveredByPlane ones a inp) ||| (lineEqPlane ones a cand)).testBit lane = true) ↔ _
  rw [Nat.testBit_lor, Bool.or_eq_true_iff]
  rw [coveredByPlane_correct ones a inp lane hones,
    lineEqPlane_correct ones a cand lane hones]

/-- Bitplane-validation form of a definition edge.  The three coverage premises are
exactly the lane bits produced by row-equality OR planes; no sortedness network is needed. -/
theorem definition_family_eq_insert_of_plane_coverage {n m : ℕ}
    (inp : Fin n → Fin 13 → Nat) (cand : Fin 13 → Nat)
    (out : Fin m → Fin 13 → Nat) (ones lane : Nat)
    (hones : ones.testBit lane = true)
    (hparent : ∀ i : Fin n,
      (coveredByPlane ones (inp i) out).testBit lane = true)
    (hcand : (coveredByPlane ones cand out).testBit lane = true)
    (hbwd : ∀ j : Fin m,
      (coveredByParentOrCandidatePlane ones (out j) inp cand).testBit lane = true) :
    familyAt out lane = insert (planeSet cand lane) (familyAt inp lane) := by
  apply familyAt_eq_insert_of_coverage
  · intro i
    rcases (coveredByPlane_correct ones (inp i) out lane hones).mp (hparent i) with ⟨j,hj⟩
    exact ⟨j,hj.symm⟩
  · rcases (coveredByPlane_correct ones cand out lane hones).mp hcand with ⟨j,hj⟩
    exact ⟨j,hj.symm⟩
  · intro j
    rcases (coveredByParentOrCandidatePlane_correct ones (out j) inp cand lane hones).mp (hbwd j) with h|h
    · left
      rcases h with ⟨i,hi⟩
      exact ⟨i,hi⟩
    · right
      exact h

#print axioms coveredByParentOrCandidatePlane_correct
#print axioms definition_family_eq_insert_of_plane_coverage

end E19DefinitionEdgePlaneBridge
