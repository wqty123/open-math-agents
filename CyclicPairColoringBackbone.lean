import Mathlib.Tactic

/-!
# Cyclic pair-coloring backbones

This file isolates the arithmetic backbone behind the cyclic round-robin and split-coloring
constructions.  It does not color large blocks; it only proves the reusable properties of the
natural colorings of pair edges.

For twelve labelled points, the color of `{x,y}` is `x+y+1` modulo twelve.  This coloring is
proper at every vertex and automatically satisfies the split alternative: after an unordered
pair is ordered as `x<y`, its color is either below both endpoint labels or at least both
endpoint labels.

For thirteen points, the color of `{x,y}` is `x+y` modulo thirteen.  At vertex `x`, the only
color absent from incident pair edges is the color `x+x` of the nonexistent loop.  Because two
is invertible modulo thirteen, these missing colors are distinct at distinct vertices.
-/

namespace CyclicPairColoringBackbone

/-- The cyclic color of a pair of twelve points, using zero-based vertex and color indices. -/
def cycColor12 (x y : Fin 12) : Fin 12 := x + y + 1

/-- The cyclic color of a pair of thirteen points, using zero-based vertex and color indices. -/
def cycColor13 (x y : Fin 13) : Fin 13 := x + y

/-- At vertex `x`, the color missing from all pair edges is the color of the nonexistent loop
`{x,x}`. -/
def missingColor13 (x : Fin 13) : Fin 13 := x + x

theorem cycColor12_val (x y : Fin 12) :
    (cycColor12 x y).val = (x.val + y.val + 1) % 12 := by
  rw [cycColor12, Fin.val_add, Fin.val_add]
  simp

theorem cycColor13_val (x y : Fin 13) :
    (cycColor13 x y).val = (x.val + y.val) % 13 := by
  rw [cycColor13, Fin.val_add]

theorem missingColor13_val (x : Fin 13) :
    (missingColor13 x).val = (x.val + x.val) % 13 := by
  rw [missingColor13, Fin.val_add]

/-- The twelve-point cyclic pair coloring is proper at each vertex. -/
theorem cycColor12_left_proper (x y z : Fin 12) (hyz : y ≠ z) :
    cycColor12 x y ≠ cycColor12 x z := by
  intro h
  have hv := congrArg Fin.val h
  rw [cycColor12_val, cycColor12_val] at hv
  have hyb : y.val < 12 := y.isLt
  have hzb : z.val < 12 := z.isLt
  have : y.val = z.val := by omega
  exact hyz (Fin.ext this)

/-- The twelve-point cyclic pair coloring satisfies the split-coloring alternative on every
ordered pair `x<y`: either both endpoint labels are strictly above the color, or both endpoint
labels are at most the color.  Vertex labels are one-based, as in the split-coloring literature. -/
theorem cycColor12_split (x y : Fin 12) (hxy : x < y) :
    min (x.val + 1) (y.val + 1) > (cycColor12 x y).val ∨
      max (x.val + 1) (y.val + 1) ≤ (cycColor12 x y).val := by
  rw [cycColor12_val]
  have hxlt : x.val < y.val := hxy
  have hyb : y.val < 12 := y.isLt
  have hxb : x.val < 12 := x.isLt
  have hmin : min (x.val + 1) (y.val + 1) = x.val + 1 := by omega
  have hmax : max (x.val + 1) (y.val + 1) = y.val + 1 := by omega
  rw [hmin, hmax]
  by_cases hsum : x.val + y.val + 1 < 12
  · right
    rw [Nat.mod_eq_of_lt hsum]
    omega
  · left
    have hmod : (x.val + y.val + 1) % 12 = x.val + y.val + 1 - 12 := by omega
    rw [hmod]
    omega

/-- The thirteen-point cyclic pair coloring is proper at each vertex. -/
theorem cycColor13_left_proper (x y z : Fin 13) (hyz : y ≠ z) :
    cycColor13 x y ≠ cycColor13 x z := by
  intro h
  have hv := congrArg Fin.val h
  rw [cycColor13_val, cycColor13_val] at hv
  have hyb : y.val < 13 := y.isLt
  have hzb : z.val < 13 := z.isLt
  have : y.val = z.val := by omega
  exact hyz (Fin.ext this)

/-- The loop colors missing at the thirteen vertices are all distinct. -/
theorem missingColor13_injective (x y : Fin 13)
    (h : missingColor13 x = missingColor13 y) : x = y := by
  have hv := congrArg Fin.val h
  rw [missingColor13_val, missingColor13_val] at hv
  have hxb : x.val < 13 := x.isLt
  have hyb : y.val < 13 := y.isLt
  have : x.val = y.val := by omega
  exact Fin.ext this

/-- The color missing at `x` does not occur on any pair edge incident with `x`. -/
theorem cycColor13_ne_missingColor13 (x y : Fin 13) (hxy : y ≠ x) :
    cycColor13 x y ≠ missingColor13 x := by
  rw [missingColor13]
  exact cycColor13_left_proper x y x hxy

#print axioms cycColor12_left_proper
#print axioms cycColor12_split
#print axioms cycColor13_left_proper
#print axioms missingColor13_injective
#print axioms cycColor13_ne_missingColor13

end CyclicPairColoringBackbone
