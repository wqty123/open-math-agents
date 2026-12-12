import AnchorSafeColor

/-!
# Anchored round-robin coloring interface

This file packages the remaining structural problem for triple-only terminal rows.  An anchored
coloring chooses, for every triple block, an endpoint pair `x,y`, an apex `z`, and a shield `w`
with `x+y=z+w`.  The degenerate case `w=z` is a loop/3-term-AP anchor; otherwise `z,w` must be
covered together by some large block.  The color of the block is the endpoint sum.

The theorem below proves that any proper anchored coloring immediately gives the full cyclic
round-robin terminal coloring.  Thus the remaining mathematical problem is only existence of the
anchored labeling/coloring, not the pair-edge glue.
-/

namespace AnchoredRoundRobinInterface

open Finset
open scoped Classical
open LowcliqueCyclicRoundRobinGlue
open CyclicPairColoringBackbone
open AnchorSafeColor

/-- Loop/cross anchored colors for triple blocks.  In the nondegenerate case, `w` is a shield
partner covered together with the apex `z`; in the degenerate case `w=z` and the equation is the
3-term-arithmetic-progression loop equation. -/
def AnchoredTripleColoring (L : Finset (Finset (Fin 13))) (cl : Finset (Fin 13) → Fin 13) : Prop :=
  ∀ B ∈ L, ∃ x y z w : Fin 13,
    B = ({x, y, z} : Finset (Fin 13)) ∧
    cl B = x + y ∧
    x + y = z + w ∧
    (w = z ∨ ∃ D ∈ L, z ∈ D ∧ w ∈ D)

/-- Anchored colors are safe in the exact cross-covered round-robin sense. -/
theorem cyclicCoveredSafeColor_of_anchoredTripleColoring
    {L : Finset (Finset (Fin 13))} {cl : Finset (Fin 13) → Fin 13}
    (hanch : AnchoredTripleColoring L cl) :
    ∀ B ∈ L, cyclicCoveredSafeColor L B (cl B) := by
  classical
  intro B hB
  rcases hanch B hB with ⟨x, y, z, w, hBeq, hcolor, hsum, hshield⟩
  have hT : ({x, y, z} : Finset (Fin 13)) ∈ L := by
    rw [← hBeq]
    exact hB
  have hcolor2 : cl ({x, y, z} : Finset (Fin 13)) = x + y := by
    rw [← hBeq]
    exact hcolor
  rw [hBeq, hcolor2]
  rcases hshield with hwz | ⟨D, hDL, hzD, hwD⟩
  · subst w
    have hap : x + y = 2 * z := by
      rw [hsum]
      omega
    exact cyclicCoveredSafeColor_of_loop L hT hap
  · exact cyclicCoveredSafeColor_of_cross L hT hDL hzD hwD hsum

/-- Proper anchored triple colors suffice for the full large+pair cyclic round-robin coloring.
This is a structural endpoint theorem: it isolates the exact remaining existence problem. -/
theorem exists_coloring_of_anchoredTripleColoring
    (L P : Finset (Finset (Fin 13)))
    (cl cp : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → cp e = cycColor13 x y)
    (hanch : AnchoredTripleColoring L cl)
    (hlargeproper : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B)
    (hnotinside : ∀ B ∈ L, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → {x, y} ∉ P) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L ∪ P, ∀ b ∈ L ∪ P, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  exact exists_coloring_of_cyclicCoveredSafe_largeColors L P cl cp hpair hcp
    (cyclicCoveredSafeColor_of_anchoredTripleColoring hanch) hlargeproper hnotinside

#print axioms cyclicCoveredSafeColor_of_anchoredTripleColoring
#print axioms exists_coloring_of_anchoredTripleColoring

end AnchoredRoundRobinInterface
