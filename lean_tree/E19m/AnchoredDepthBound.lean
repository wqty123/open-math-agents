import E19m.HighcliqueLegality

/-!
Depth cutoff justification for anchored saturation certificates.

Every anchored core has six size-at-least-3 blocks, hence core cost at least 12.  Every further
size-3/4/5 block costs at least 2, so after five extensions the remaining budget is too small
for any further legal block.  This is the semantic reason the bitstream may stop one-step
saturation at extension depth five.
-/

namespace E19AnchoredDepthBound

open E19HighcliqueLegality
open E19SupportReachability

theorem excessCost_ge_two_of_three_le (A : Finset (Fin 13)) (hA : 3 ≤ A.card) :
    2 ≤ excessCost A := by
  have hc : 3 ≤ A.card.choose 2 := by
    have hc3 : (3 : ℕ).choose 2 = 3 := by norm_num
    rw [← hc3]
    exact Nat.choose_le_choose 2 hA
  dsimp [excessCost]
  omega

theorem core_cost_ge_twelve (core : Finset (Finset (Fin 13))) (hcard : core.card = 6)
    (hsize : ∀ A ∈ core, 3 ≤ A.card) :
    12 ≤ familyCost core := by
  have hterm : ∀ A ∈ core, 2 ≤ excessCost A := fun A hA => excessCost_ge_two_of_three_le A (hsize A hA)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, hcard] at hsum
  dsimp [familyCost]
  simpa using hsum

theorem extension_cost_ge_two_mul_card (ext : Finset (Finset (Fin 13)))
    (hsize : ∀ A ∈ ext, 3 ≤ A.card) :
    2 * ext.card ≤ familyCost ext := by
  have hterm : ∀ A ∈ ext, 2 ≤ excessCost A := fun A hA => excessCost_ge_two_of_three_le A (hsize A hA)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const] at hsum
  dsimp [familyCost]
  simpa [Finset.sum_const, nsmul_eq_mul, Nat.mul_comm] using hsum

/-- Depth-five nodes are terminal for cost reasons: no size-at-least-3 block can be added
without exceeding cost 23. -/
theorem no_depth_six_of_cost23
    (core ext : Finset (Finset (Fin 13)))
    (hcorecard : core.card = 6)
    (hcoresize : ∀ A ∈ core, 3 ≤ A.card)
    (hextsize : ∀ A ∈ ext, 3 ≤ A.card)
    (hcost : familyCost core + familyCost ext ≤ 23) :
    ext.card ≤ 5 := by
  have hc := core_cost_ge_twelve core hcorecard hcoresize
  have he := extension_cost_ge_two_mul_card ext hextsize
  omega

#print axioms no_depth_six_of_cost23

end E19AnchoredDepthBound
