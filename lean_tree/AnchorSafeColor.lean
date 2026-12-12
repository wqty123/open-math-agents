import CyclicCoveredRoundRobinGlue

/-!
# Anchor equations imply cyclic covered safety

Loop anchors and geometric cross-shield anchors are the two linear mechanisms used by the
arithmetic-progression construction.  This file proves that either mechanism makes the canonical
anchor color safe for its triple in the exact cross-covered sense required by the round-robin
glue.
-/

namespace AnchorSafeColor

open Finset
open scoped Classical
open LowcliqueCyclicRoundRobinGlue

/-- In a loop-anchor arithmetic progression `x+y = 2z`, the canonical color `x+y` is safe for
the triple `{x,y,z}`: the endpoints are paired with each other and the apex is a loop. -/
theorem cyclicCoveredSafeColor_of_loop
    (L : Finset (Finset (Fin 13))) {x y z : Fin 13}
    (hT : ({x, y, z} : Finset (Fin 13)) ∈ L)
    (hap : x + y = 2 * z) :
    cyclicCoveredSafeColor L ({x, y, z} : Finset (Fin 13)) (x + y) := by
  classical
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with hax | hay | haz
  · subst a
    right
    refine ⟨({x, y, z} : Finset (Fin 13)), hT, by simp, ?_⟩
    have hp : cyclicPartner13 (x + y) x = y := by
      rw [cyclicPartner13]
      omega
    rw [hp]
    simp
  · subst a
    right
    refine ⟨({x, y, z} : Finset (Fin 13)), hT, by simp, ?_⟩
    have hp : cyclicPartner13 (x + y) y = x := by
      rw [cyclicPartner13]
      omega
    rw [hp]
    simp
  · subst a
    left
    rw [cyclicPartner13]
    omega

/-- In a cross-shield anchor `x+y = z+w`, the canonical color `x+y` is safe for `{x,y,z}` when
the apex `z` and its shield partner `w` are covered together by some large block `D`. -/
theorem cyclicCoveredSafeColor_of_cross
    (L : Finset (Finset (Fin 13))) {x y z w : Fin 13} {D : Finset (Fin 13)}
    (hT : ({x, y, z} : Finset (Fin 13)) ∈ L)
    (hD : D ∈ L) (hzD : z ∈ D) (hwD : w ∈ D)
    (hcross : x + y = z + w) :
    cyclicCoveredSafeColor L ({x, y, z} : Finset (Fin 13)) (x + y) := by
  classical
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with hax | hay | haz
  · subst a
    right
    refine ⟨({x, y, z} : Finset (Fin 13)), hT, by simp, ?_⟩
    have hp : cyclicPartner13 (x + y) x = y := by
      rw [cyclicPartner13]
      omega
    rw [hp]
    simp
  · subst a
    right
    refine ⟨({x, y, z} : Finset (Fin 13)), hT, by simp, ?_⟩
    have hp : cyclicPartner13 (x + y) y = x := by
      rw [cyclicPartner13]
      omega
    rw [hp]
    simp
  · subst a
    right
    refine ⟨D, hD, hzD, ?_⟩
    have hp : cyclicPartner13 (x + y) z = w := by
      rw [cyclicPartner13]
      omega
    rw [hp]
    exact hwD

#print axioms cyclicCoveredSafeColor_of_loop
#print axioms cyclicCoveredSafeColor_of_cross

end AnchorSafeColor
