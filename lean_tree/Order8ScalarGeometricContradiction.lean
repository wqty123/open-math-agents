import Order8ScalarTreeReflection
import Order8ScalarGeometricBridge
import Order8CoverProfileGlue
import Order8GeometricPermits

namespace Order8ScalarGeometricContradiction

open E19Order8CoverCounting
open Order8ScalarGeometricBridge
open Order8ScalarScanInstances
open E19Order8CoverProfileGlue
open E19Order8ArithmeticGlue
open E19Order8GeometricPermits

/-- The geometrically extracted order-8 point-clique cover cannot simultaneously pass the
arithmetic exceptional filter: it would transport to a completion of one of the six scalar
exact-cover targets, all of which are excluded by kernel-certified search trees. -/
theorem false_of_pointCliqueCover_permitsArithmetic
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hperm : E19Order8CoverCounting.Aggregate.permitsArithmetic
      [countAA (pointCliqueCover B), countAB (pointCliqueCover B), countBB (pointCliqueCover B),
       countAAB (pointCliqueCover B), countABB (pointCliqueCover B), countBBB (pointCliqueCover B),
       countAABB (pointCliqueCover B), countABBB (pointCliqueCover B), countAABBB (pointCliqueCover B)] = true) :
    False := by
  let F := pointCliqueCover B
  have hpkg := pointCliqueCover_exact_cover_package B linear adj_iff
  have hm := pointCliqueCover_exceptional_aggregate B linear adj_iff hperm
  have ht := scalarTargetOfCover_eq_exceptional_target F hm
  have hcomp := completion_candidateCover_empty F hpkg.1 hpkg.2.1 hpkg.2.2
  rcases ht with h0|h1|h2|h3|h4|h5
  · rw [h0] at hcomp
    exact no_completion_scalar_target0 ⟨candidateCover F,hcomp⟩
  · rw [h1] at hcomp
    exact no_completion_scalar_target1 ⟨candidateCover F,hcomp⟩
  · rw [h2] at hcomp
    exact no_completion_scalar_target2 ⟨candidateCover F,hcomp⟩
  · rw [h3] at hcomp
    exact no_completion_scalar_target3 ⟨candidateCover F,hcomp⟩
  · rw [h4] at hcomp
    exact no_completion_scalar_target4 ⟨candidateCover F,hcomp⟩
  · rw [h5] at hcomp
    exact no_completion_scalar_target5 ⟨candidateCover F,hcomp⟩


/-- Sharp remaining interface: the only geometric inputs still needed are the incidence cap,
incidence-cost bound, and support lower bound.  Once those are supplied, the extracted cover is
impossible. -/
theorem false_of_pointCliqueCover_profile
    {α : Type*} [Fintype α] [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hbnd : ∀ x ∈ incidenceList (pointCliqueCover B), x ≤ 5)
    (hcost : incCost (incidenceList (pointCliqueCover B)) ≤ 23)
    (hsupport : 12 ≤
      (pointCliqueCover B).card + 24 - (incidenceList (pointCliqueCover B)).sum +
        countEq (incidenceList (pointCliqueCover B)) 4 +
        2 * countEq (incidenceList (pointCliqueCover B)) 5) :
    False := by
  exact false_of_pointCliqueCover_permitsArithmetic B linear adj_iff
    (E19Order8CoverProfileGlue.pointCliqueCover_permitsArithmetic_of_profile B adj_iff
      hbnd hcost hsupport)


/-- Final geometric order-8 obstruction: eight linear blocks of sizes `3..5`, with total
cost at most `23` and support at least `12`, cannot realize the lowclique order-8 case. -/
theorem false_of_pointCliqueCover_geometry
    {α : Type*} [DecidableEq α] (B : Fin 8 → Finset α)
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hcost : (∑ i : Fin 8, costOf ((B i).card)) ≤ 23)
    (hsupport : 12 ≤ (corePoints B).card) :
    False := by
  exact false_of_pointCliqueCover_permitsArithmetic B linear adj_iff
    (pointCliqueCover_permitsArithmetic_of_geometry B linear adj_iff hsize hcost hsupport)

#print axioms false_of_pointCliqueCover_geometry

#print axioms false_of_pointCliqueCover_profile

#print axioms false_of_pointCliqueCover_permitsArithmetic

end Order8ScalarGeometricContradiction
