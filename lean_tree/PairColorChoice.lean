import CyclicCoveredRoundRobinGlue

namespace PairColorChoice
open CyclicPairColoringBackbone LowcliqueCyclicRoundRobinGlue
open scoped Classical

noncomputable def pairX (e : Finset (Fin 13)) : Fin 13 :=
  if h : e.card = 2 then Classical.choose (Finset.card_eq_two.mp h) else 0

noncomputable def pairY (e : Finset (Fin 13)) : Fin 13 :=
  if h : e.card = 2 then
    Classical.choose (Classical.choose_spec (Finset.card_eq_two.mp h))
  else 0

theorem pair_eq_endpoints (e : Finset (Fin 13)) (h : e.card = 2) :
    pairX e ≠ pairY e ∧ e = {pairX e, pairY e} := by
  unfold pairX pairY
  simp [h]
  exact Classical.choose_spec (Classical.choose_spec (Finset.card_eq_two.mp h))

noncomputable def pairColor (e : Finset (Fin 13)) : Fin 13 :=
  cycColor13 (pairX e) (pairY e)

theorem cycColor13_comm (x y : Fin 13) : cycColor13 x y = cycColor13 y x := by
  rw [cycColor13]
  exact add_comm x y

theorem pairColor_eq_of_mem (e : Finset (Fin 13)) (hcard : e.card = 2)
    {x y : Fin 13} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    pairColor e = cycColor13 x y := by
  have hend := pair_eq_endpoints e hcard
  have hxyset : e = {x,y} := eq_pair_of_card_two_of_mem_of_mem hcard hxy hx hy
  have hp := hend.2
  rw [hp] at hxyset
  have hmemx : x ∈ ({pairX e, pairY e} : Finset (Fin 13)) := by
    rw [← hp]; exact hx
  have hmemy : y ∈ ({pairX e, pairY e} : Finset (Fin 13)) := by
    rw [← hp]; exact hy
  simp at hmemx hmemy
  rcases hmemx with rfl | rfl
  · rcases hmemy with rfl | rfl
    · contradiction
    · rfl
  · rcases hmemy with rfl | rfl
    · rw [pairColor, cycColor13_comm]
    · contradiction

#print axioms pairColor_eq_of_mem
end PairColorChoice
