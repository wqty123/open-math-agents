import Mathlib.Tactic
import CyclicPairColoringBackbone

/-!
# Cyclic round-robin glue for large blocks

A color class of the thirteen-point cyclic pair coloring consists of pairs `{x, c-x}`.  Thus a
large block can safely receive cyclic color `c` exactly when, for every vertex `x` of the block,
the partner `c-x` either is `x` itself or also lies in the block.  Otherwise the pair edge from
`x` to its outside partner would still be present and would conflict with the large block.

This file formalizes that glue.  It reduces the cyclic round-robin construction of a full proper
coloring to the remaining problem of assigning a safe cyclic color to every large block, with
distinct colors on intersecting large blocks.
-/

namespace LowcliqueCyclicRoundRobinGlue

open Finset
open scoped Classical
open CyclicPairColoringBackbone

/-- The cyclic partner of `x` in color class `c`. -/
def cyclicPartner13 (c x : Fin 13) : Fin 13 := c - x

/-- A large block is safe for cyclic color `c` when no vertex has its color-`c` partner outside
the block.  This stronger same-block notion is useful for small-order certificates, but is not
the terminal round-robin condition. -/
def cyclicSafeColor (B : Finset (Fin 13)) (c : Fin 13) : Prop :=
  ∀ x ∈ B, cyclicPartner13 c x = x ∨ cyclicPartner13 c x ∈ B

/-- The exact terminal safety condition: at every vertex of `B`, the color-`c` partner either is
the vertex itself or is covered together with it in some large block.  The covering block need not
be `B`; this distinction is essential because most deep round-robin witnesses use cross-block
shielding. -/
def cyclicCoveredSafeColor (L : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (c : Fin 13) : Prop :=
  ∀ x ∈ B, cyclicPartner13 c x = x ∨
    ∃ D : Finset (Fin 13), D ∈ L ∧ x ∈ D ∧ cyclicPartner13 c x ∈ D

theorem cyclicCoveredSafeColor_of_sameBlock
    (L : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) (c : Fin 13) (hB : B ∈ L)
    (h : cyclicSafeColor B c) : cyclicCoveredSafeColor L B c := by
  intro x hx
  rcases h x hx with hloop | hmem
  · exact Or.inl hloop
  · exact Or.inr ⟨B, hB, hx, hmem⟩

theorem cycColor13_partner (c x : Fin 13) :
    cycColor13 x (cyclicPartner13 c x) = c := by
  rw [cycColor13, cyclicPartner13]
  omega

theorem cyclicPartner13_involutive (c x : Fin 13) :
    cyclicPartner13 c (cyclicPartner13 c x) = x := by
  rw [cyclicPartner13, cyclicPartner13]
  omega

theorem cyclicPartner13_eq_left_of_cycColor13 (x y : Fin 13) :
    cyclicPartner13 (cycColor13 x y) x = y := by
  rw [cyclicPartner13, cycColor13]
  omega

theorem cyclicPartner13_eq_right_of_cycColor13 (x y : Fin 13) :
    cyclicPartner13 (cycColor13 x y) y = x := by
  rw [cyclicPartner13, cycColor13]
  omega

/-- The apex-anchor sufficient condition for a triple.  If the anchor edge `x,y` determines the
cyclic color, and the apex `z` is either the loop vertex of that color or is covered together
with its partner in some large block, then the whole triple is safe for that color.  The covering
block for `z` may be different from the triple itself. -/
theorem cyclicCoveredSafeColor_triple_anchor
    (L : Finset (Finset (Fin 13))) {x y z : Fin 13}
    (hB : ({x, y, z} : Finset (Fin 13)) ∈ L)
    (hzsafe : cyclicPartner13 (cycColor13 x y) z = z ∨
      ∃ D : Finset (Fin 13), D ∈ L ∧ z ∈ D ∧
        cyclicPartner13 (cycColor13 x y) z ∈ D) :
    cyclicCoveredSafeColor L ({x, y, z} : Finset (Fin 13)) (cycColor13 x y) := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with hvx | hvy | hvz
  · subst v
    right
    refine ⟨{x, y, z}, hB, by simp, ?_⟩
    rw [cyclicPartner13_eq_left_of_cycColor13 x y]
    simp
  · subst v
    right
    refine ⟨{x, y, z}, hB, by simp, ?_⟩
    rw [cyclicPartner13_eq_right_of_cycColor13 x y]
    simp
  · subst v
    exact hzsafe

/-- A chosen cyclic color of a triple is apex-anchored when it is the color of one internal edge
`x,y`, while the opposite apex `z` is either the loop vertex or is cross-block shielded. -/
def cyclicTripleAnchorColor (L : Finset (Finset (Fin 13))) (B : Finset (Fin 13))
    (c : Fin 13) : Prop :=
  ∃ x y z : Fin 13,
    B = ({x, y, z} : Finset (Fin 13)) ∧
    c = cycColor13 x y ∧
    (cyclicPartner13 c z = z ∨
      ∃ D : Finset (Fin 13), D ∈ L ∧ z ∈ D ∧ cyclicPartner13 c z ∈ D)

theorem cyclicCoveredSafeColor_of_tripleAnchor
    (L : Finset (Finset (Fin 13))) {B : Finset (Fin 13)} {c : Fin 13}
    (hB : B ∈ L) (h : cyclicTripleAnchorColor L B c) :
    cyclicCoveredSafeColor L B c := by
  obtain ⟨x, y, z, hBeq, hceq, hzsafe⟩ := h
  subst B
  subst c
  exact cyclicCoveredSafeColor_triple_anchor L hB hzsafe

/-- The remaining structural object: an ordinary proper coloring of the large-block intersection
graph in which every triple color is apex-anchored. -/
def apexAnchoredRoundRobinColoring (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ cl : Finset (Fin 13) → Fin 13,
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B) ∧
    ∀ B ∈ L, cyclicTripleAnchorColor L B (cl B)


theorem eq_pair_of_card_two_of_mem_of_mem {e : Finset (Fin 13)} (he : e.card = 2)
    {x y : Fin 13} (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    e = {x, y} := by
  classical
  have hsub : ({x, y} : Finset (Fin 13)) ⊆ e := by
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  have hcardxy : ({x, y} : Finset (Fin 13)).card = 2 := by simp [hxy]
  exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

/-- If pair edges are colored by the thirteen-point cyclic rule, pair edges intersecting at a
vertex receive distinct colors. -/
theorem cyclic_pair_color_proper
    (P : Finset (Finset (Fin 13))) (cp : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → cp e = cycColor13 x y)
    {e f : Finset (Fin 13)} (heP : e ∈ P) (hfP : f ∈ P)
    (hef : e ≠ f) (hmeet : (e ∩ f).Nonempty) :
    cp e ≠ cp f := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  have hxe : x ∈ e := (Finset.mem_inter.mp hx).1
  have hxf : x ∈ f := (Finset.mem_inter.mp hx).2
  obtain ⟨y, hye, hyx⟩ := Finset.exists_mem_ne (by rw [hpair e heP]; norm_num) x
  have hye' : y ∈ e := hye
  obtain ⟨z, hzf, hzx⟩ := Finset.exists_mem_ne (by rw [hpair f hfP]; norm_num) x
  have hxe' : x ∈ e := hxe
  have hxf' : x ∈ f := hxf
  have hepair := eq_pair_of_card_two_of_mem_of_mem (hpair e heP) hyx.symm hxe' hye'
  have hfpair := eq_pair_of_card_two_of_mem_of_mem (hpair f hfP) hzx.symm hxf' hzf
  have hyz : y ≠ z := by
    intro h
    subst z
    have : e = f := by rw [hepair, hfpair]
    exact hef this
  rw [hcp e heP x hxe' y hye' hyx.symm, hcp f hfP x hxf' z hzf hzx.symm]
  exact cycColor13_left_proper x y z hyz

/-- Cyclic round-robin glue.  Given large blocks carrying pairwise proper safe cyclic colors,
and pair blocks carrying the cyclic pair coloring, the combined large/pair family is properly
colored.  The hypothesis `hnotinside` says exactly that no residual pair edge is already covered
inside a large block. -/
theorem exists_coloring_of_cyclicCoveredSafe_largeColors
    (L P : Finset (Finset (Fin 13)))
    (cl cp : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → cp e = cycColor13 x y)
    (hsafe : ∀ B ∈ L, cyclicCoveredSafeColor L B (cl B))
    (hlargeproper : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B)
    (hnotinside : ∀ B ∈ L, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → {x, y} ∉ P) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L ∪ P, ∀ b ∈ L ∪ P, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  use fun a => if a ∈ L then cl a else cp a
  intro a ha b hb hne hmeet
  change (if a ∈ L then cl a else cp a) ≠ (if b ∈ L then cl b else cp b)
  have ha' : a ∈ L ∨ a ∈ P := by simpa [Finset.mem_union] using ha
  have hb' : b ∈ L ∨ b ∈ P := by simpa [Finset.mem_union] using hb
  by_cases haL : a ∈ L
  · by_cases hbL : b ∈ L
    · rw [if_pos haL, if_pos hbL]
      exact hlargeproper a haL b hbL hne hmeet
    · rw [if_pos haL, if_neg hbL]
      have hbP : b ∈ P := by
        rcases hb' with hbL' | hbP'
        · exact False.elim (hbL hbL')
        · exact hbP'
      obtain ⟨x, hx⟩ := hmeet
      have hxa : x ∈ a := (Finset.mem_inter.mp hx).1
      have hxb : x ∈ b := (Finset.mem_inter.mp hx).2
      obtain ⟨y, hyb, hyx⟩ := Finset.exists_mem_ne (by rw [hpair b hbP]; norm_num) x
      have hxb' : x ∈ b := hxb
      have hbpair := eq_pair_of_card_two_of_mem_of_mem (hpair b hbP) hyx.symm hxb' hyb
      intro hcolors
      have hcpb : cp b = cycColor13 x y := hcp b hbP x hxb' y hyb hyx.symm
      have hycolor : cycColor13 x y = cl a := by
        rw [← hcpb]
        exact hcolors.symm
      have hpartner : y = cyclicPartner13 (cl a) x := by
        have hp : cycColor13 x y = cycColor13 x (cyclicPartner13 (cl a) x) := by
          rw [hycolor, cycColor13_partner]
        by_cases hp2 : y = cyclicPartner13 (cl a) x
        · exact hp2
        · have hneproper := cycColor13_left_proper x y (cyclicPartner13 (cl a) x) hp2
          exact False.elim (hneproper hp)
      have hpinside := hsafe a haL x hxa
      rcases hpinside with hloop | hcov
      · rw [hpartner, hloop] at hyx
        exact hyx rfl
      · obtain ⟨D, hDL, hxD, hpD⟩ := hcov
        have hyD : y ∈ D := by
          rw [← hpartner] at hpD
          exact hpD
        have hnotinP : ({x, y} : Finset (Fin 13)) ∉ P :=
          hnotinside D hDL x hxD y hyD hyx.symm
        rw [← hbpair] at hnotinP
        exact hnotinP hbP
  · by_cases hbL : b ∈ L
    · rw [if_neg haL, if_pos hbL]
      have haP : a ∈ P := by
        rcases ha' with haL' | haP'
        · exact False.elim (haL haL')
        · exact haP'
      obtain ⟨x, hx⟩ := hmeet
      have hxa : x ∈ a := (Finset.mem_inter.mp hx).1
      have hxb : x ∈ b := (Finset.mem_inter.mp hx).2
      obtain ⟨y, hya, hyx⟩ := Finset.exists_mem_ne (by rw [hpair a haP]; norm_num) x
      have hxa' : x ∈ a := hxa
      have hapair := eq_pair_of_card_two_of_mem_of_mem (hpair a haP) hyx.symm hxa' hya
      intro hcolors
      have hcpa : cp a = cycColor13 x y := hcp a haP x hxa' y hya hyx.symm
      have hycolor : cycColor13 x y = cl b := by
        rw [← hcpa]
        exact hcolors
      have hpartner : y = cyclicPartner13 (cl b) x := by
        have hp : cycColor13 x y = cycColor13 x (cyclicPartner13 (cl b) x) := by
          rw [hycolor, cycColor13_partner]
        by_cases hp2 : y = cyclicPartner13 (cl b) x
        · exact hp2
        · have hneproper := cycColor13_left_proper x y (cyclicPartner13 (cl b) x) hp2
          exact False.elim (hneproper hp)
      have hpinside := hsafe b hbL x hxb
      rcases hpinside with hloop | hcov
      · rw [hpartner, hloop] at hyx
        exact hyx rfl
      · obtain ⟨D, hDL, hxD, hpD⟩ := hcov
        have hyD : y ∈ D := by
          rw [← hpartner] at hpD
          exact hpD
        have hnotinP : ({x, y} : Finset (Fin 13)) ∉ P :=
          hnotinside D hDL x hxD y hyD hyx.symm
        rw [← hapair] at hnotinP
        exact hnotinP haP
    · rw [if_neg haL, if_neg hbL]
      have haP : a ∈ P := by
        rcases ha' with haL' | haP'
        · exact False.elim (haL haL')
        · exact haP'
      have hbP : b ∈ P := by
        rcases hb' with hbL' | hbP'
        · exact False.elim (hbL hbL')
        · exact hbP'
      exact cyclic_pair_color_proper P cp hpair hcp haP hbP hne hmeet

/-- Apex-anchored round-robin large-block colorings complete to proper colorings of the
large/pair union. -/
theorem exists_coloring_of_apexAnchoredRoundRobinColoring
    (L P : Finset (Finset (Fin 13)))
    (cp : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → cp e = cycColor13 x y)
    (hnotinside : ∀ B ∈ L, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → {x, y} ∉ P)
    (hanchor : apexAnchoredRoundRobinColoring L) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L ∪ P, ∀ b ∈ L ∪ P, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  obtain ⟨cl, hlargeproper, hanchors⟩ := hanchor
  exact exists_coloring_of_cyclicCoveredSafe_largeColors L P cl cp hpair hcp
    (fun B hB => cyclicCoveredSafeColor_of_tripleAnchor L hB (hanchors B hB))
    hlargeproper hnotinside


/-- Coefficients of the explicit parametric labeling of the unique nonstar `K5` exact-five
critical core.  Vertex `i` receives label `t * coeff[i]` in `Z13`. -/
def nonstarCoreCoeff (v : Fin 7) : Fin 13 :=
  ![0, 1, 9, 12, 2, 4, 8] v

/-- The parametric nonstar-core vertex labeling. -/
def nonstarCoreLabel (t : Fin 13) (v : Fin 7) : Fin 13 :=
  t * nonstarCoreCoeff v

theorem nonstarCoreCoeff_injective : Function.Injective nonstarCoreCoeff := by
  decide

theorem nonstarCoreLabel_injective (t : Fin 13) (ht : t ≠ 0) :
    Function.Injective (nonstarCoreLabel t) := by
  fin_cases t <;> first | contradiction | decide

/-- Coefficients of the five induced core colors, in the canonical block order
`012,034,056,135,146`. -/
def nonstarCoreColorCoeff (v : Fin 5) : Fin 13 :=
  ![9, 1, 12, 3, 10] v

/-- The induced nonstar-core colors are pairwise distinct for every nonzero scale. -/
theorem nonstarCoreColorCoeff_injective : Function.Injective nonstarCoreColorCoeff := by
  decide

theorem nonstarCoreColor_injective (t : Fin 13) (ht : t ≠ 0) :
    Function.Injective fun v : Fin 5 => t * nonstarCoreColorCoeff v := by
  fin_cases t <;> first | contradiction | decide

/-- The five cross-shield equations of the nonstar core.  In order they correspond to
apex/anchor choices `1|02`, `0|34`, `0|56`, `1|35`, and `1|46`. -/
theorem nonstarCore_crossShieldEquations (t : Fin 13) :
    t * nonstarCoreCoeff 0 + t * nonstarCoreCoeff 2 =
      t * nonstarCoreCoeff 1 + t * nonstarCoreCoeff 6 ∧
    t * nonstarCoreCoeff 3 + t * nonstarCoreCoeff 4 =
      t * nonstarCoreCoeff 0 + t * nonstarCoreCoeff 1 ∧
    t * nonstarCoreCoeff 5 + t * nonstarCoreCoeff 6 =
      t * nonstarCoreCoeff 0 + t * nonstarCoreCoeff 3 ∧
    t * nonstarCoreCoeff 3 + t * nonstarCoreCoeff 5 =
      t * nonstarCoreCoeff 1 + t * nonstarCoreCoeff 4 ∧
    t * nonstarCoreCoeff 4 + t * nonstarCoreCoeff 6 =
      t * nonstarCoreCoeff 1 + t * nonstarCoreCoeff 2 := by
  simp [nonstarCoreCoeff]
  omega

#print axioms nonstarCoreCoeff_injective
#print axioms nonstarCoreLabel_injective
#print axioms nonstarCoreColor_injective
#print axioms nonstarCore_crossShieldEquations

#print axioms exists_coloring_of_cyclicCoveredSafe_largeColors
#print axioms exists_coloring_of_apexAnchoredRoundRobinColoring
#print axioms cyclic_pair_color_proper

end LowcliqueCyclicRoundRobinGlue
