import HindmanSplitColoring

/-!
# Round-robin modulo-13 pair colors are split after deleting one vertex

If the remaining twelve points are labeled `1,…,12` in cyclic order, the modulo-13 round-robin
color `(x+y) % 13` is always pointwise split for the pair `{x,y}`: when the sum does not wrap it
is above both endpoints, and when it wraps it is below both endpoints.
-/

namespace HindmanRoundRobin13SplitBackbone

open HindmanSplitColoring

/-- The modulo-13 round-robin color of any pair of nonzero residues `1,…,12` is split in the
Hindman pointwise sense. -/
theorem split_pair_roundrobin13 (x y : ℕ) (hx0 : 1 ≤ x) (hx12 : x ≤ 12)
    (hy0 : 1 ≤ y) (hy12 : y ≤ 12) :
    Split {x, y} ((x + y) % 13) := by
  by_cases hsum : x + y < 13
  · right
    intro z hz
    simp at hz
    have hzle : z ≤ x + y := by
      rcases hz with rfl | rfl <;> omega
    have hc : (x + y) % 13 = x + y := Nat.mod_eq_of_lt hsum
    rw [hc]
    exact hzle
  · left
    intro z hz
    have hle : 13 ≤ x + y := by omega
    have hlt13 : x + y - 13 < 13 := by omega
    have hc : (x + y) % 13 = x + y - 13 := by
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt13]
    rw [hc]
    simp at hz
    have hgt : x + y - 13 < z := by
      rcases hz with rfl | rfl <;> omega
    exact hgt

#print axioms split_pair_roundrobin13

end HindmanRoundRobin13SplitBackbone
