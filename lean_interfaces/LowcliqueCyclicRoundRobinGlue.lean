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


/-! ## Finite small-critical-core classification interfaces

The following definitions state the exact finite case split used by the structural round-robin
proof.  They are interfaces: the census-backed classification proposition is stated separately from
the finite witnesses and does not yet include a proof term. -/

/-- Canonical star `K5` core: five triples through one center. -/

def canonicalK5StarCore : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 7, 8}, {0, 9, 10}}

/-- Canonical nonstar `K5` core. -/

def canonicalK5NonstarCore : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}}

/-- Canonical representative of K4-only hypertype `1`. -/

def canonicalK4Hyper1Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {0, 6, 9}, {2, 4, 6}, {1, 4, 11}, {0, 5, 12}}

/-- Canonical representative of K4-only hypertype `2`. -/

def canonicalK4Hyper2Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 5, 7}, {1, 8, 9}, {3, 6, 8}, {2, 7, 8}, {1, 7, 10}, {8, 11, 12}, {3, 7, 11}}

/-- Canonical representative of K4-only hypertype `3`. -/

def canonicalK4Hyper3Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {0, 6, 9}, {2, 9, 12}, {2, 3, 7}, {1, 10, 12}, {1, 4, 6}}

/-- Canonical representative of K4-only hypertype `4`. -/

def canonicalK4Hyper4Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 9}, {1, 4, 6}, {1, 11, 12}, {6, 10, 12}, {6, 9, 11}}

/-- Canonical representative of K4-only hypertype `5`. -/

def canonicalK4Hyper5Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {1, 3, 5}, {2, 6, 9}, {2, 10, 11}, {0, 6, 10}, {2, 5, 12}, {1, 4, 10}}

/-- Canonical representative of K4-only hypertype `6`. -/

def canonicalK4Hyper6Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {7, 8, 9}, {7, 10, 11}, {1, 3, 7}, {2, 3, 11}, {1, 9, 11}, {0, 7, 12}}

/-- Canonical representative of K4-only hypertype `7`. -/

def canonicalK4Hyper7Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 5, 6}, {0, 7, 8}, {1, 3, 9}, {1, 4, 5}, {7, 9, 10}, {1, 6, 7}, {5, 7, 12}}

/-- Canonical representative of K4-only hypertype `8`. -/

def canonicalK4Hyper8Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 7, 8}, {1, 3, 9}, {3, 5, 10}, {1, 4, 7}, {4, 5, 8}}

/-- Canonical representative of K4-only hypertype `9`. -/

def canonicalK4Hyper9Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {1, 5, 6}, {5, 7, 9}, {0, 10, 11}, {1, 9, 10}, {6, 9, 12}, {1, 3, 11}, {7, 10, 12}}

/-- Canonical representative of K4-only hypertype `10`. -/

def canonicalK4Hyper10Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 7, 8}, {2, 5, 10}, {1, 5, 7}, {3, 6, 10}, {4, 6, 7}}

/-- Canonical representative of K4-only hypertype `11`. -/

def canonicalK4Hyper11Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {0, 7, 8}, {1, 3, 9}, {1, 4, 5}, {2, 8, 9}, {2, 6, 7}}

/-- Canonical representative of K4-only hypertype `12`. -/

def canonicalK4Hyper12Core : Finset (Finset (Fin 13)) :=
  {{0, 1, 2}, {7, 8, 9}, {7, 10, 11}, {1, 3, 7}, {0, 9, 10}, {2, 3, 11}, {1, 9, 11}, {2, 4, 9}}


/-- Vertex-permutation isomorphism of triple-block hypergraphs.  Block order is irrelevant because
both sides are finite sets. -/
def hypergraphIsomorphic (C D : Finset (Finset (Fin 13))) : Prop :=
  ∃ e : Fin 13 ≃ Fin 13,
    D = C.image (Finset.map e.toEmbedding)

/-- A coloring of the block-intersection graph by fewer than `k` abstract colors. -/
def properIntersectionColoringBounded (C : Finset (Finset (Fin 13))) (k : Nat) : Prop :=
  ∃ cl : Finset (Fin 13) → Nat,
    (∀ B ∈ C, cl B < k) ∧
    ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B

/-- Exact five-criticality of a block-intersection hypergraph: five colors suffice, four do not,
and deleting any single block makes the rest four-colorable. -/
def fiveCriticalIntersectionCore (C : Finset (Finset (Fin 13))) : Prop :=
  properIntersectionColoringBounded C 5 ∧
  ¬ properIntersectionColoringBounded C 4 ∧
  ∀ B ∈ C, properIntersectionColoringBounded (C.erase B) 4

/-- Linear triple-system side condition for lowclique rows. -/
def linearTripleFamily (C : Finset (Finset (Fin 13))) : Prop :=
  (∀ B ∈ C, B.card = 3) ∧
  ∀ A ∈ C, ∀ B ∈ C, A ≠ B → (A ∩ B).card ≤ 1

/-- Full support on thirteen vertices. -/
def fullSupport13 (L : Finset (Finset (Fin 13))) : Prop :=
  ∀ v : Fin 13, ∃ B ∈ L, v ∈ B

/-- Exact-five depth-eleven/support-thirteen row conditions relevant to the census. -/
def depth11Support13ExactFiveRow (L : Finset (Finset (Fin 13))) : Prop :=
  L.card = 11 ∧ linearTripleFamily L ∧ fullSupport13 L ∧
    properIntersectionColoringBounded L 5 ∧ ¬ properIntersectionColoringBounded L 4

/-- Minimum-cardinality five-critical subfamily. -/
def minimumFiveCriticalSubfamily (L C : Finset (Finset (Fin 13))) : Prop :=
  C ⊆ L ∧ fiveCriticalIntersectionCore C ∧
    ∀ D : Finset (Finset (Fin 13)), D ⊆ L → fiveCriticalIntersectionCore D → C.card ≤ D.card

/-- The finite type union verified for small minimum critical cores. -/
def smallClassifiedCoreType (C : Finset (Finset (Fin 13))) : Prop :=
  hypergraphIsomorphic C canonicalK5StarCore ∨
  hypergraphIsomorphic C canonicalK5NonstarCore ∨
  hypergraphIsomorphic C canonicalK4Hyper1Core ∨
  hypergraphIsomorphic C canonicalK4Hyper2Core ∨
  hypergraphIsomorphic C canonicalK4Hyper3Core ∨
  hypergraphIsomorphic C canonicalK4Hyper4Core ∨
  hypergraphIsomorphic C canonicalK4Hyper5Core ∨
  hypergraphIsomorphic C canonicalK4Hyper6Core ∨
  hypergraphIsomorphic C canonicalK4Hyper7Core ∨
  hypergraphIsomorphic C canonicalK4Hyper8Core ∨
  hypergraphIsomorphic C canonicalK4Hyper9Core ∨
  hypergraphIsomorphic C canonicalK4Hyper10Core ∨
  hypergraphIsomorphic C canonicalK4Hyper11Core ∨
  hypergraphIsomorphic C canonicalK4Hyper12Core

/-- Exact finite-classification proposition for small minimum critical cores in the depth-eleven,
support-thirteen exact-five census.  This is a statement interface, not yet a proved theorem. -/
def smallCriticalCoreClassificationStatement : Prop :=
  ∀ L C : Finset (Finset (Fin 13)),
    depth11Support13ExactFiveRow L →
    minimumFiveCriticalSubfamily L C →
    (C.card = 5 ∨ C.card = 7 ∨ C.card = 8) →
    smallClassifiedCoreType C



/-! ## Triangular linear-system extension interface

The finite core constructions are meant to be the first triangular block of a larger homogeneous
linear system over `ZMod 13`.  The unknown is an injective vertex labeling.  Every chosen anchor
contributes either an ideal arithmetic-progression equation `x+y=2z` or a cross-shield equation
`x+y=z+w`.  Nondegeneracy means injectivity of the labeling plus distinct induced colors on
intersecting blocks. -/

/-- A homogeneous linear form on thirteen `ZMod 13` vertex labels. -/
def LinearForm13 := Fin 13 → ZMod 13

/-- Evaluate a linear form on a vertex labeling. -/
def evalLinearForm13 (a : LinearForm13) (x : Fin 13 → ZMod 13) : ZMod 13 :=
  ∑ v : Fin 13, a v * x v

/-- Coordinate linear form. -/
def coordForm13 (u : Fin 13) : LinearForm13 :=
  fun v => if v = u then 1 else 0

/-- The two possible anchor equation shapes.  `ideal x y z` represents `x+y=2z`; `cross x y z w`
represents `x+y=z+w`.  In both cases `x,y` is the internal anchor edge and `z` is the opposite
apex of the triple. -/
inductive AnchorShape13 where
  | ideal (x y z : Fin 13)
  | cross (x y z w : Fin 13)

/-- Homogeneous linear equation associated with an anchor shape. -/
def anchorShapeForm : AnchorShape13 → LinearForm13
  | .ideal x y z => fun v => coordForm13 x v + coordForm13 y v - 2 * coordForm13 z v
  | .cross x y z w => fun v =>
      coordForm13 x v + coordForm13 y v - coordForm13 z v - coordForm13 w v

/-- Cyclic color induced by the internal anchor edge. -/
def anchorShapeColor (x : Fin 13 → ZMod 13) : AnchorShape13 → ZMod 13
  | .ideal u v _ => x u + x v
  | .cross u v _ _ => x u + x v

/-- The shape anchors exactly the triple `{x,y,z}`.  For a cross-shielded anchor, the partner
vertex `w` is required to be covered together with the apex `z` in some ambient large block. -/
def validAnchorShape (L : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : AnchorShape13 → Prop
  | .ideal x y z => B = ({x, y, z} : Finset (Fin 13)) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z
  | .cross x y z w =>
      B = ({x, y, z} : Finset (Fin 13)) ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ z ≠ w ∧
        ∃ D ∈ L, z ∈ D ∧ w ∈ D

/-- A triangular extension witness.  The core anchors are solved first; the attachment anchors use
the remaining degrees of freedom.  Injectivity and properness are explicit nondegeneracy
requirements. -/
def triangularLinearExtensionWitness
    (L C : Finset (Finset (Fin 13)))
    (coreAnchor attachAnchor : Finset (Fin 13) → AnchorShape13)
    (x : Fin 13 → ZMod 13) : Prop :=
  Function.Injective x ∧
  (∀ B ∈ C, validAnchorShape L B (coreAnchor B)) ∧
  (∀ B ∈ L, B ∉ C → validAnchorShape L B (attachAnchor B)) ∧
  (∀ B ∈ C, evalLinearForm13 (anchorShapeForm (coreAnchor B)) x = 0) ∧
  (∀ B ∈ L, B ∉ C → evalLinearForm13 (anchorShapeForm (attachAnchor B)) x = 0) ∧
  (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty →
    (if A ∈ C then anchorShapeColor x (coreAnchor A) else anchorShapeColor x (attachAnchor A)) ≠
    (if B ∈ C then anchorShapeColor x (coreAnchor B) else anchorShapeColor x (attachAnchor B)))

/-- Hard existence half of the triangular extension theorem for small classified critical cores.
The core equations are triangularly preconditioned by the finite core construction, while the
attachment equations absorb the remaining degrees of freedom. -/
def triangularLinearSystemExistenceStatement : Prop :=
  ∀ L C : Finset (Finset (Fin 13)),
    depth11Support13ExactFiveRow L →
    minimumFiveCriticalSubfamily L C →
    smallClassifiedCoreType C →
    ∃ coreAnchor attachAnchor x,
      triangularLinearExtensionWitness L C coreAnchor attachAnchor x

/-- Strengthened attachment validity observed in the strict validation experiments: every
attachment cross-shield is already covered inside the critical core.  Ideal anchors need no shield
block. -/
def validCoreShieldedAttachShape
    (L C : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : AnchorShape13 → Prop
  | .ideal x y z => validAnchorShape L B (.ideal x y z)
  | .cross x y z w =>
      validAnchorShape L B (.cross x y z w) ∧
        ∃ D ∈ C, z ∈ D ∧ w ∈ D

/-- The strengthened two-level triangular witness: core blocks are anchored first, and every
attachment either is ideal or is cross-shielded directly by the core. -/
def coreShieldedTriangularLinearExtensionWitness
    (L C : Finset (Finset (Fin 13)))
    (coreAnchor attachAnchor : Finset (Fin 13) → AnchorShape13)
    (x : Fin 13 → ZMod 13) : Prop :=
  triangularLinearExtensionWitness L C coreAnchor attachAnchor x ∧
    ∀ B ∈ L, B ∉ C → validCoreShieldedAttachShape L C B (attachAnchor B)

/-- Whether an anchor shape is a cross-shield equation rather than a loop/AP equation. -/
def anchorShapeIsCross : AnchorShape13 → Bool
  | .ideal _ _ _ => false
  | .cross _ _ _ _ => true

/-- Number of cross-shield equations used in a hybrid loop/cross anchor assignment. -/
def hybridCrossCount
    (L C : Finset (Finset (Fin 13)))
    (coreAnchor attachAnchor : Finset (Fin 13) → AnchorShape13) : Nat :=
  (L.filter fun B =>
      if B ∈ C then anchorShapeIsCross (coreAnchor B) else anchorShapeIsCross (attachAnchor B)).card

/-- Budgeted hybrid form of the triangular theorem: loop/AP anchors are the backbone and at most
`budget` blocks use cross-shield correction equations. -/
def hybridLoopCrossTriangularSystemExistenceStatement (budget : Nat) : Prop :=
  ∀ L C : Finset (Finset (Fin 13)),
    depth11Support13ExactFiveRow L →
    minimumFiveCriticalSubfamily L C →
    smallClassifiedCoreType C →
    ∃ coreAnchor attachAnchor x,
      triangularLinearExtensionWitness L C coreAnchor attachAnchor x ∧
      hybridCrossCount L C coreAnchor attachAnchor ≤ budget

/-- Strong form of the triangular extension theorem suggested by row-level experiments. -/
def coreShieldedTriangularLinearSystemExistenceStatement : Prop :=
  ∀ L C : Finset (Finset (Fin 13)),
    depth11Support13ExactFiveRow L →
    minimumFiveCriticalSubfamily L C →
    smallClassifiedCoreType C →
    ∃ coreAnchor attachAnchor x,
      coreShieldedTriangularLinearExtensionWitness L C coreAnchor attachAnchor x

#print triangularLinearSystemExistenceStatement
#print coreShieldedTriangularLinearSystemExistenceStatement
#print hybridLoopCrossTriangularSystemExistenceStatement


/-! ## Loop-apex combinatorial properness

For a loop/AP anchor, the induced color is twice the label of the chosen apex.  Consequently,
once the vertex labeling is injective, properness of a loop-only backbone is independent of the
linear algebra: it is exactly the combinatorial requirement that intersecting blocks receive
distinct apices.  In particular, a system of distinct representatives for the apex choices gives
proper loop colors automatically.  The remaining difficulty is purely algebraic: whether the
associated homogeneous AP equations have an injective direction in their null space. -/

/-- An apex choice inside every block. -/
def apexChoiceInBlocks (L : Finset (Finset (Fin 13))) (apex : Finset (Fin 13) → Fin 13) : Prop :=
  ∀ B ∈ L, apex B ∈ B

/-- Distinct blocks receive distinct apices.  This stronger SDR form implies the intersectionwise
properness condition needed by a loop-only backbone. -/
def apexChoiceDistinct (L : Finset (Finset (Fin 13))) (apex : Finset (Fin 13) → Fin 13) : Prop :=
  ∀ A ∈ L, ∀ B ∈ L, A ≠ B → apex A ≠ apex B

/-- Doubling is injective on `ZMod 13`. -/
theorem zmod13_two_mul_injective : Function.Injective fun a : ZMod 13 => 2 * a := by
  intro a b h
  have h7 : (7 : ZMod 13) * 2 = 1 := by decide
  have hscale := congrArg (fun t : ZMod 13 => 7 * t) h
  have hrw : 7 * (2 * a) = 7 * (2 * b) := hscale
  rw [← mul_assoc, ← mul_assoc, h7, one_mul, one_mul] at hrw
  exact hrw

/-- If distinct blocks receive distinct apices, then their loop/AP colors are distinct for every
injective vertex labeling.  This isolates the purely combinatorial part of the loop-backbone
problem. -/
theorem loopApexColorsProperOfDistinct
    (L : Finset (Finset (Fin 13))) (apex : Finset (Fin 13) → Fin 13)
    (x : Fin 13 → ZMod 13)
    (hinj : Function.Injective x) (hdistinct : apexChoiceDistinct L apex) :
    ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty →
      2 * x (apex A) ≠ 2 * x (apex B) := by
  intro A hA B hB hne _
  have hapex : apex A ≠ apex B := hdistinct A hA B hB hne
  have hlabels : x (apex A) ≠ x (apex B) := fun h => hapex (hinj h)
  intro hcolor
  exact hlabels (zmod13_two_mul_injective hcolor)

/-- The same conclusion phrased in terms of actual loop-anchor edge colors after using the AP
equation `x+y=2z`. -/
def loopApexBackbonePropernessStatement : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ∀ apex : Finset (Fin 13) → Fin 13,
      apexChoiceInBlocks L apex →
      apexChoiceDistinct L apex →
      ∀ x : Fin 13 → ZMod 13,
        Function.Injective x →
        ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty →
          2 * x (apex A) ≠ 2 * x (apex B)

theorem loopApexBackbonePropernessStatement_proved : loopApexBackbonePropernessStatement := by
  intro L apex _ hdistinct x hinj A hA B hB hne hinter
  exact loopApexColorsProperOfDistinct L apex x hinj hdistinct A hA B hB hne hinter


/-- Exact finite Hall/SDR statement for depth-eleven/support-thirteen linear triple rows.
The short counting proof is recorded in the structural analysis artifact; this Lean interface
separates that finite matching input from the algebraic anchor problem. -/
def linearTripleFullSupport11ApexSDRStatement : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    L.card = 11 →
    linearTripleFamily L →
    fullSupport13 L →
    ∃ apex : Finset (Fin 13) → Fin 13,
      apexChoiceInBlocks L apex ∧ apexChoiceDistinct L apex


/-! ## Vertex-factorized generalized safe-color lists

The generalized terminal safety condition factorizes through individual vertices.  For a fixed
injective vertex labeling `x`, the colors locally safe at a vertex `v` are exactly the pair sums
`x v + x y` where `y` ranges over the closed coverage neighborhood of `v` in the large-block
family.  Consequently the safe list of a triple is the intersection of its three vertex sumsets.
This is the precise algebraic structure input to the block-intersection list-coloring problem. -/

/-- Two vertices are covered together by a large block. -/
def coveredTogether (L : Finset (Finset (Fin 13))) (u v : Fin 13) : Prop :=
  ∃ D : Finset (Fin 13), D ∈ L ∧ u ∈ D ∧ v ∈ D

/-- Colors locally safe at one vertex under a vertex labeling.  They are precisely sums with the
closed coverage neighborhood of that vertex. -/
def labeledVertexSafeColor
    (L : Finset (Finset (Fin 13))) (x : Fin 13 → ZMod 13)
    (u : Fin 13) (c : ZMod 13) : Prop :=
  ∃ v : Fin 13,
    c = x u + x v ∧
    (v = u ∨ coveredTogether L u v)

/-- Closed coverage neighborhood of a vertex: the vertex itself plus every vertex sharing a
large block with it. -/
def closedCoverageNeighborhood
    (L : Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Fin 13) :=
  insert v (((L.filter fun B => v ∈ B).biUnion id))

/-- Finite vertex sumset generating all locally safe colors at `v`. -/
def vertexColorSumset
    (L : Finset (Finset (Fin 13))) (x : Fin 13 → ZMod 13)
    (v : Fin 13) : Finset (ZMod 13) :=
  (closedCoverageNeighborhood L v).image fun u => x v + x u

/-- Exact cardinality interface for the vertex sumset in a linear triple family.  Linearity makes
the blocks through `v` disjoint outside `v`, so the closed neighborhood has `2r+1` vertices when
`v` has incidence `r`; injectivity of the labeling preserves that cardinality exactly. -/
def vertexColorSumsetCardinalityStatement : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    linearTripleFamily L →
    ∀ x : Fin 13 → ZMod 13,
      Function.Injective x →
      ∀ v : Fin 13,
        (vertexColorSumset L x v).card =
          2 * ((L.filter fun B => v ∈ B).card) + 1

/-- Finite membership form of the vertex-factorization interface. -/
def vertexColorSumsetMembershipCorrect : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ∀ x : Fin 13 → ZMod 13,
      ∀ v : Fin 13,
        ∀ c : ZMod 13,
          c ∈ vertexColorSumset L x v ↔ labeledVertexSafeColor L x v c

/-- Generalized safety of a cyclic color for a large block under a vertex labeling. -/
def labeledCoveredSafeColor
    (L : Finset (Finset (Fin 13))) (x : Fin 13 → ZMod 13)
    (B : Finset (Fin 13)) (c : ZMod 13) : Prop :=
  ∀ u ∈ B, labeledVertexSafeColor L x u c

/-- The safe list of a block is the intersection of its vertex-wise safe colors.  This is a
definitional theorem, but it is the central factorization used by the structural analysis. -/
theorem labeledCoveredSafeColor_iff_vertexwise
    (L : Finset (Finset (Fin 13))) (x : Fin 13 → ZMod 13)
    (B : Finset (Fin 13)) (c : ZMod 13) :
    labeledCoveredSafeColor L x B c ↔
      ∀ u ∈ B, labeledVertexSafeColor L x u c :=
  Iff.rfl

/-- A proper generalized safe-list coloring of the large-block intersection graph. -/
def generalizedSafeListColoring
    (L : Finset (Finset (Fin 13))) (x : Fin 13 → ZMod 13) : Prop :=
  ∃ cl : Finset (Fin 13) → ZMod 13,
    (∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B) ∧
    ∀ B ∈ L, labeledCoveredSafeColor L x B (cl B)

/-- Properness of the labeled cyclic coloring on residual pair edges. -/
theorem labeled_pair_color_proper
    (x : Fin 13 → ZMod 13) (hinj : Function.Injective x)
    (P : Finset (Finset (Fin 13))) (cp : Finset (Fin 13) → ZMod 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → cp e = x u + x v)
    {e f : Finset (Fin 13)} (heP : e ∈ P) (hfP : f ∈ P)
    (hef : e ≠ f) (hmeet : (e ∩ f).Nonempty) :
    cp e ≠ cp f := by
  classical
  obtain ⟨u, hu⟩ := hmeet
  have hue : u ∈ e := (Finset.mem_inter.mp hu).1
  have huf : u ∈ f := (Finset.mem_inter.mp hu).2
  obtain ⟨v, hve, hvu⟩ := Finset.exists_mem_ne (by rw [hpair e heP]; norm_num) u
  obtain ⟨w, hwf, hwu⟩ := Finset.exists_mem_ne (by rw [hpair f hfP]; norm_num) u
  have hepair := eq_pair_of_card_two_of_mem_of_mem (hpair e heP) hvu.symm hue hve
  have hfpair := eq_pair_of_card_two_of_mem_of_mem (hpair f hfP) hwu.symm huf hwf
  have hvw : v ≠ w := by
    intro h
    subst w
    have : e = f := by rw [hepair, hfpair]
    exact hef this
  intro hcolors
  rw [hcp e heP u hue v hve hvu.symm, hcp f hfP u huf w hwf hwu.symm] at hcolors
  have hxvw : x v = x w := by
    exact add_left_cancel hcolors
  have hveqw : v = w := hinj hxvw
  exact hvw hveqw

/-- Terminal glue in labeled coordinates.  A generalized safe-list coloring of the large blocks,
together with the labeled cyclic coloring of residual pair edges, gives a proper coloring of the
whole large/pair family.  This is the direct semantic output of the AP-list-coloring route. -/
theorem exists_zmod_coloring_of_generalizedSafeListColoring
    (L P : Finset (Finset (Fin 13)))
    (x : Fin 13 → ZMod 13)
    (cp : Finset (Fin 13) → ZMod 13)
    (hinj : Function.Injective x)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → cp e = x u + x v)
    (hnotinside : ∀ B ∈ L, ∀ u ∈ B, ∀ v ∈ B, u ≠ v → {u, v} ∉ P)
    (hgencolor : generalizedSafeListColoring L x) :
    ∃ c : Finset (Fin 13) → ZMod 13,
      ∀ a ∈ L ∪ P, ∀ b ∈ L ∪ P, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  obtain ⟨cl, hlargeproper, hsafe⟩ := hgencolor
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
      obtain ⟨u, hu⟩ := hmeet
      have hua : u ∈ a := (Finset.mem_inter.mp hu).1
      have hub : u ∈ b := (Finset.mem_inter.mp hu).2
      obtain ⟨v, hvb, hvu⟩ := Finset.exists_mem_ne (by rw [hpair b hbP]; norm_num) u
      have hbpair := eq_pair_of_card_two_of_mem_of_mem (hpair b hbP) hvu.symm hub hvb
      intro hcolors
      have hcpb : cp b = x u + x v := hcp b hbP u hub v hvb hvu.symm
      have huvcolor : x u + x v = cl a := by
        rw [← hcpb]
        exact hcolors.symm
      obtain ⟨w, hweq, hwcov⟩ := hsafe a haL u hua
      have hxvw : x v = x w := by
        have hsum : x u + x v = x u + x w := by rw [huvcolor, hweq]
        exact add_left_cancel hsum
      have hveqw : v = w := hinj hxvw
      subst w
      rcases hwcov with hwself | hwcovered
      · exact hvu hwself
      · obtain ⟨D, hDL, huD, hvD⟩ := hwcovered
        have hnotinP : ({u, v} : Finset (Fin 13)) ∉ P :=
          hnotinside D hDL u huD v hvD hvu.symm
        rw [← hbpair] at hnotinP
        exact hnotinP hbP
  · by_cases hbL : b ∈ L
    · rw [if_neg haL, if_pos hbL]
      have haP : a ∈ P := by
        rcases ha' with haL' | haP'
        · exact False.elim (haL haL')
        · exact haP'
      obtain ⟨u, hu⟩ := hmeet
      have hua : u ∈ a := (Finset.mem_inter.mp hu).1
      have hub : u ∈ b := (Finset.mem_inter.mp hu).2
      obtain ⟨v, hva, hvu⟩ := Finset.exists_mem_ne (by rw [hpair a haP]; norm_num) u
      have hapair := eq_pair_of_card_two_of_mem_of_mem (hpair a haP) hvu.symm hua hva
      intro hcolors
      have hcpa : cp a = x u + x v := hcp a haP u hua v hva hvu.symm
      have huvcolor : x u + x v = cl b := by
        rw [← hcpa]
        exact hcolors
      obtain ⟨w, hweq, hwcov⟩ := hsafe b hbL u hub
      have hxvw : x v = x w := by
        have hsum : x u + x v = x u + x w := by rw [huvcolor, hweq]
        exact add_left_cancel hsum
      have hveqw : v = w := hinj hxvw
      subst w
      rcases hwcov with hwself | hwcovered
      · exact hvu hwself
      · obtain ⟨D, hDL, huD, hvD⟩ := hwcovered
        have hnotinP : ({u, v} : Finset (Fin 13)) ∉ P :=
          hnotinside D hDL u huD v hvD hvu.symm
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
      exact labeled_pair_color_proper x hinj P cp hpair hcp haP hbP hne hmeet

/-- Structural target suggested by the loop-backbone experiments: find an injective labeling whose
induced vertex-sumset lists color the block-intersection graph. -/
def generalizedSafeListColoringExistenceStatement : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    depth11Support13ExactFiveRow L →
    ∃ x : Fin 13 → ZMod 13,
      Function.Injective x ∧ generalizedSafeListColoring L x


/-- A pure loop/AP anchor system under a labeling: every block uses an ideal arithmetic-progression
equation and the labeling is injective. -/
def pureLoopAPLabelingWitness
    (L : Finset (Finset (Fin 13)))
    (anchor : Finset (Fin 13) → AnchorShape13)
    (x : Fin 13 → ZMod 13) : Prop :=
  Function.Injective x ∧
  (∀ B ∈ L, validAnchorShape L B (anchor B)) ∧
  (∀ B ∈ L, anchorShapeIsCross (anchor B) = false) ∧
  ∀ B ∈ L, evalLinearForm13 (anchorShapeForm (anchor B)) x = 0

/-- Exact AP-list-coloring proposition: whenever a pure loop/AP injective affine labeling exists,
its induced generalized safe-color lists color the block-intersection graph.  This is the sharp
structural theorem isolated by the row scans. -/
def apListColoringTheoremStatement : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    ∀ anchor : Finset (Fin 13) → AnchorShape13,
      ∀ x : Fin 13 → ZMod 13,
        depth11Support13ExactFiveRow L →
        pureLoopAPLabelingWitness L anchor x →
        generalizedSafeListColoring L x

/-- Rows of the pure loop/AP type.  A positive-density but not universal family of rows has this
form; exceptional rows are expected to need a low-cross hybrid system. -/
def pureLoopAPRow (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ anchor : Finset (Fin 13) → AnchorShape13,
    ∃ x : Fin 13 → ZMod 13,
      pureLoopAPLabelingWitness L anchor x

/-- In `ZMod 13`, multiplication by `7` is division by `2`. -/
theorem zmod13_two_mul_seven (t : ZMod 13) : 2 * (7 * t) = t := by
  revert t
  decide

/-- The three possible labels that can complete a leaf triple `{v,a,b}` as an arithmetic
progression.  The first case puts the leaf `v` in the middle; the other two put `a` or `b` in the
middle. -/
def leafTargetDisjunction (xa xb m : ZMod 13) : Prop :=
  m = 7 * (xa + xb) ∨ m = 2 * xa - xb ∨ m = 2 * xb - xa

/-- Updating one leaf coordinate to a value unused by the other coordinates preserves
injectivity, provided the old labeling was already injective off that leaf. -/
theorem injective_update_leaf
    (x0 : Fin 13 → ZMod 13) (v : Fin 13) (m : ZMod 13)
    (hoff : ∀ u w : Fin 13, u ≠ v → w ≠ v → x0 u = x0 w → u = w)
    (hmiss : ∀ u : Fin 13, u ≠ v → x0 u ≠ m) :
    Function.Injective (Function.update x0 v m) := by
  intro u w h
  by_cases hu : u = v
  · by_cases hw : w = v
    · simp [hu, hw]
    · subst u
      have hmw : m = x0 w := by
        calc m = Function.update x0 v m v := by simp
          _ = Function.update x0 v m w := h
          _ = x0 w := Function.update_of_ne hw m x0
      exact False.elim ((hmiss w hw) hmw.symm)
  · by_cases hw : w = v
    · subst w
      have hum : x0 u = m := by
        calc x0 u = Function.update x0 v m u := (Function.update_of_ne hu m x0).symm
          _ = Function.update x0 v m v := h
          _ = m := by simp
      exact False.elim ((hmiss u hu) hum)
    · have huv : Function.update x0 v m u = x0 u := Function.update_of_ne hu m x0
      have hwv : Function.update x0 v m w = x0 w := Function.update_of_ne hw m x0
      exact hoff u w hu hw (by rw [← huv, ← hwv]; exact h)

/-- Exact leaf-extension step at the labeling/orientation layer.  If the unique unused label is
one of the three leaf-target values, then updating the leaf to that label makes the leaf triple a
modular arithmetic progression in one of its three midpoint orientations.  The remaining missing
ingredient for induction is not this algebra but proving that the smaller witness can always be
chosen so that its unused label lies in this three-element target set. -/
theorem leaf_extension_ap
    (x0 : Fin 13 → ZMod 13) (v a b : Fin 13) (m : ZMod 13)
    (hva : v ≠ a) (hvb : v ≠ b) (hab : a ≠ b)
    (hm : leafTargetDisjunction (x0 a) (x0 b) m) :
    ∃ x y z : Fin 13,
      ({x, y, z} : Finset (Fin 13)) = {v, a, b} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        Function.update x0 v m x + Function.update x0 v m y =
          2 * Function.update x0 v m z := by
  have xva : Function.update x0 v m a = x0 a := Function.update_of_ne hva.symm m x0
  have xvb : Function.update x0 v m b = x0 b := Function.update_of_ne hvb.symm m x0
  have xvv : Function.update x0 v m v = m := by simp
  rcases hm with hmid | hleft | hright
  · refine ⟨a,b,v,?_,hab,hva.symm,hvb.symm,?_⟩
    · ext u; simp [or_comm, or_left_comm]
    · rw[xva,xvb,xvv,hmid]
      exact (zmod13_two_mul_seven (x0 a + x0 b)).symm
  · refine ⟨v,b,a,?_,hvb,hva,hab.symm,?_⟩
    · ext u; simp [or_comm, or_left_comm]
    · rw[xvv,xvb,xva,hleft]
      ring
  · refine ⟨v,a,b,?_,hva,hvb,hab,?_⟩
    · ext u; simp [or_comm, or_left_comm]
    · rw[xvv,xva,xvb,hright]
      ring

/-- Protection lemma for leaf extension of safe-list colorings.  If the leaf vertex `v` is
absent from every block of the reduced family, then the color `x v + x a` cannot be safe at `a` in
that reduced family: its partner at `a` would have to be the missing leaf.  Thus colors of this
form are automatically unused by every reduced-block safe-list color.  This is the first coloring
layer of the leaf-peeling argument. -/
theorem leaf_protected_color_not_reduced_safe
    (L : Finset (Finset (Fin 13))) (x : Fin 13 → ZMod 13)
    (hinj : Function.Injective x) (v a : Fin 13) (hva : v ≠ a)
    (hvabs : ∀ E ∈ L, v ∉ E) :
    ¬ labeledVertexSafeColor L x a (x v + x a) := by
  intro hs
  obtain ⟨w, hsum, hw⟩ := hs
  have hxw : x w = x v := by
    have h : x a + x w = x a + x v := by
      calc x a + x w = x v + x a := by rw [← hsum, add_comm]
      _ = x a + x v := by rw [add_comm]
    exact add_left_cancel h
  have hwv : w = v := hinj hxw
  subst w
  rcases hw with hself | hcov
  · exact hva hself
  · obtain ⟨E,hE,haE,hvE⟩ := hcov
    exact hvabs E hE hvE

/-- If every block containing `v` is the same leaf triple `{v,a,b}`, then every color safe at
`v` is one of only three colors: the leaf paired with itself, with `a`, or with `b`.  Together with
`leaf_protected_color_not_reduced_safe`, this reduces leaf coloring extension to a three-color
local obstruction problem. -/
theorem leaf_safe_color_one_of_three
    (L : Finset (Finset (Fin 13))) (x : Fin 13 → ZMod 13)
    (v a b : Fin 13) (c : ZMod 13)
    (hleaf : ∀ E ∈ L, v ∈ E → E = ({v,a,b} : Finset (Fin 13)))
    (hsafe : labeledVertexSafeColor L x v c) :
    c = 2 * x v ∨ c = x v + x a ∨ c = x v + x b := by
  obtain ⟨w,hsum,hw⟩ := hsafe
  rcases hw with hself | hcov
  · subst w
    left
    rw [hsum]
    ring
  · obtain ⟨E,hE,hvE,hwE⟩ := hcov
    have hEw : E = ({v,a,b} : Finset (Fin 13)) := hleaf E hE hvE
    have hwmem : w ∈ ({v,a,b} : Finset (Fin 13)) := by rwa [← hEw]
    simp at hwmem
    rcases hwmem with rfl | rfl | rfl
    · left
      rw [hsum]
      ring
    · right; left
      exact hsum
    · right; right
      exact hsum

/-- Modular arithmetic-progression predicate for an unordered triple, with all three midpoint
orientations allowed. -/
def zmodAP3 (a b c : ZMod 13) : Prop :=
  a + b = 2 * c ∨ a + c = 2 * b ∨ b + c = 2 * a

instance zmodAP3dec (a b c : ZMod 13) : Decidable (zmodAP3 a b c) := by
  unfold zmodAP3
  infer_instance

/-- Four nonzero residues lying in four distinct antipodal pairs. -/
def zmodDistinctAntipodal4 (a d e f : ZMod 13) : Prop :=
  a ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ f ≠ 0 ∧
  a ≠ d ∧ a ≠ -d ∧ a ≠ e ∧ a ≠ -e ∧ a ≠ f ∧ a ≠ -f ∧
  d ≠ e ∧ d ≠ -e ∧ d ≠ f ∧ d ≠ -f ∧
  e ≠ f ∧ e ≠ -f

instance zmodDistinctAntipodal4dec (a d e f : ZMod 13) :
    Decidable (zmodDistinctAntipodal4 a d e f) := by
  unfold zmodDistinctAntipodal4
  infer_instance

/-- Finite obstruction lemma for the repeated-pair sign-tetrahedron branch.  At most two of the
three displayed sign faces can simultaneously be modular arithmetic progressions when `u,v,w` lie
in distinct antipodal pairs.  This is a complete kernel-checked finite fact, not a scan artifact. -/
theorem zmodBCFSignFaceObstruction :
    ∀ u v w : ZMod 13,
      u ≠ 0 → v ≠ 0 → w ≠ 0 →
      u ≠ v → u ≠ -v →
      u ≠ w → u ≠ -w →
      v ≠ w → v ≠ -w →
      ¬ (zmodAP3 u v w ∧ zmodAP3 (-u) w (-v) ∧ zmodAP3 u (-w) (-v)) := by
  decide

/-- Finite obstruction lemma for the first `ADEF` sign-tetrahedron completion. -/
theorem zmodADEFSignFaceObstruction1 :
    ∀ a d e f : ZMod 13,
      zmodDistinctAntipodal4 a d e f →
      ¬ (zmodAP3 a d f ∧ zmodAP3 (-d) e f ∧ zmodAP3 (-a) (-e) f ∧
        zmodAP3 a (-d) (-e)) := by
  decide

/-- Finite obstruction lemma for the complementary `ADEF` sign-tetrahedron completion. -/
theorem zmodADEFSignFaceObstruction2 :
    ∀ a d e f : ZMod 13,
      zmodDistinctAntipodal4 a d e f →
      ¬ (zmodAP3 a d f ∧ zmodAP3 (-d) e f ∧ zmodAP3 (-a) (-e) f ∧
        zmodAP3 (-a) d e) := by
  decide

/-- **Conjecture AP13.**  Every depth-eleven, full-support, exactly-five-chromatic linear
triple row admits a pure arithmetic-progression embedding: an injective labeling of its thirteen
vertices by `ZMod 13` under which every triple, after a suitable choice of midpoint, satisfies the
AP equation.  Equivalently, every such row is a `pureLoopAPRow`. -/
def arithmeticProgressionEmbeddingStatement : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    depth11Support13ExactFiveRow L →
    pureLoopAPRow L

/-- A labeling has at most one colliding unordered pair.  Since there are thirteen vertices and
thirteen labels, a nonzero collision count of one means exactly one repeated label and exactly one
missing label. -/
def atMostOneLabelCollision13 (x : Fin 13 → ZMod 13) : Prop :=
  ∀ a b c d : Fin 13,
    a < b → c < d →
    x a = x b → x c = x d →
    a = c ∧ b = d

/-- A pure loop/AP system whose labeling is injective except for at most one forced collision.
The rare pure-AP-infeasible rows currently attain exactly this nearly-injective form. -/
def nearlyInjectiveLoopAPWitness
    (L : Finset (Finset (Fin 13)))
    (anchor : Finset (Fin 13) → AnchorShape13)
    (x : Fin 13 → ZMod 13) : Prop :=
  atMostOneLabelCollision13 x ∧
  (∀ B ∈ L, validAnchorShape L B (anchor B)) ∧
  (∀ B ∈ L, anchorShapeIsCross (anchor B) = false) ∧
  ∀ B ∈ L, evalLinearForm13 (anchorShapeForm (anchor B)) x = 0

/-- Nearly-AP backbone target.  This is weaker than AP13 but is the precise backbone needed by the
one-cross repair route for exceptional rows. -/
def nearlyInjectiveLoopAPEmbeddingStatement : Prop :=
  ∀ L : Finset (Finset (Fin 13)),
    depth11Support13ExactFiveRow L →
    ∃ anchor : Finset (Fin 13) → AnchorShape13,
      ∃ x : Fin 13 → ZMod 13,
        nearlyInjectiveLoopAPWitness L anchor x

/-- Combined structural target: pure rows are handled by the AP-list-coloring theorem, while every
remaining row has a one-cross hybrid triangular witness. -/
def pureOrOneCrossHybridArchitectureStatement : Prop :=
  (∀ L : Finset (Finset (Fin 13)),
    ∀ anchor : Finset (Fin 13) → AnchorShape13,
      ∀ x : Fin 13 → ZMod 13,
        depth11Support13ExactFiveRow L →
        pureLoopAPLabelingWitness L anchor x →
        generalizedSafeListColoring L x) ∧
  (∀ L C : Finset (Finset (Fin 13)),
    depth11Support13ExactFiveRow L →
    minimumFiveCriticalSubfamily L C →
    smallClassifiedCoreType C →
    ¬ pureLoopAPRow L →
    ∃ coreAnchor attachAnchor x,
      triangularLinearExtensionWitness L C coreAnchor attachAnchor x ∧
      hybridCrossCount L C coreAnchor attachAnchor ≤ 1)




/-! ## Explicit finite core witness tables

The following witness theorems are finite computational verifications of the canonical core
constructions.  They are split into small units so kernel `decide` does not traverse a large nested
conjunction or a classical decidability instance. -/

/-- Extended injective labels for canonical K4 hypertype `1`. -/

def k4Hyper1Labels (v : Fin 13) : Fin 13 :=
  ![6, 1, 8, 4, 0, 9, 11, 2, 3, 5, 12, 7, 10] v

theorem k4Hyper1Labels_injective : Function.Injective k4Hyper1Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `1`. -/

theorem k4Hyper1Core_anchor_0 :
    (k4Hyper1Labels 0 + k4Hyper1Labels 2 = 1 ∧ ((1 : Fin 13) - k4Hyper1Labels 1 = k4Hyper1Labels 4 ∧ (1 : Fin 13) ∈ ({1, 4, 11} : Finset (Fin 13)) ∧ (4 : Fin 13) ∈ ({1, 4, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `1`. -/

theorem k4Hyper1Core_anchor_1 :
    (k4Hyper1Labels 3 + k4Hyper1Labels 4 = 4 ∧ ((4 : Fin 13) - k4Hyper1Labels 0 = k4Hyper1Labels 6 ∧ (0 : Fin 13) ∈ ({0, 6, 9} : Finset (Fin 13)) ∧ (6 : Fin 13) ∈ ({0, 6, 9} : Finset (Fin 13)))) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `1`. -/

theorem k4Hyper1Core_anchor_2 :
    (k4Hyper1Labels 1 + k4Hyper1Labels 5 = 10 ∧ ((10 : Fin 13) - k4Hyper1Labels 3 = k4Hyper1Labels 0 ∧ (3 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `1`. -/

theorem k4Hyper1Core_anchor_3 :
    (k4Hyper1Labels 6 + k4Hyper1Labels 9 = 3 ∧ ((3 : Fin 13) - k4Hyper1Labels 0 = k4Hyper1Labels 12 ∧ (0 : Fin 13) ∈ ({0, 5, 12} : Finset (Fin 13)) ∧ (12 : Fin 13) ∈ ({0, 5, 12} : Finset (Fin 13)))) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `1`. -/

theorem k4Hyper1Core_anchor_4 :
    (k4Hyper1Labels 2 + k4Hyper1Labels 6 = 6 ∧ ((6 : Fin 13) - k4Hyper1Labels 4 = k4Hyper1Labels 0 ∧ (4 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `1`. -/

theorem k4Hyper1Core_anchor_5 :
    (k4Hyper1Labels 4 + k4Hyper1Labels 11 = 7 ∧ ((7 : Fin 13) - k4Hyper1Labels 1 = k4Hyper1Labels 0 ∧ (1 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `1`. -/

theorem k4Hyper1Core_anchor_6 :
    (k4Hyper1Labels 5 + k4Hyper1Labels 12 = 6 ∧ ((6 : Fin 13) - k4Hyper1Labels 0 = k4Hyper1Labels 4 ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (4 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `1`. -/

theorem k4Hyper1Core_properColors :
    ((1 : Fin 13) ≠ (4 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (7 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `2`. -/

def k4Hyper2Labels (v : Fin 13) : Fin 13 :=
  ![5, 12, 6, 9, 3, 2, 0, 8, 10, 7, 11, 4, 1] v

theorem k4Hyper2Labels_injective : Function.Injective k4Hyper2Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `2`. -/

theorem k4Hyper2Core_anchor_0 :
    (k4Hyper2Labels 0 + k4Hyper2Labels 2 = 11 ∧ (11 : Fin 13) - k4Hyper2Labels 1 = k4Hyper2Labels 1) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `2`. -/

theorem k4Hyper2Core_anchor_1 :
    (k4Hyper2Labels 5 + k4Hyper2Labels 7 = 10 ∧ (10 : Fin 13) - k4Hyper2Labels 0 = k4Hyper2Labels 0) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `2`. -/

theorem k4Hyper2Core_anchor_2 :
    (k4Hyper2Labels 8 + k4Hyper2Labels 9 = 4 ∧ ((4 : Fin 13) - k4Hyper2Labels 1 = k4Hyper2Labels 0 ∧ (1 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `2`. -/

theorem k4Hyper2Core_anchor_3 :
    (k4Hyper2Labels 3 + k4Hyper2Labels 6 = 9 ∧ ((9 : Fin 13) - k4Hyper2Labels 8 = k4Hyper2Labels 1 ∧ (8 : Fin 13) ∈ ({1, 8, 9} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 8, 9} : Finset (Fin 13)))) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `2`. -/

theorem k4Hyper2Core_anchor_4 :
    (k4Hyper2Labels 2 + k4Hyper2Labels 7 = 1 ∧ ((1 : Fin 13) - k4Hyper2Labels 8 = k4Hyper2Labels 11 ∧ (8 : Fin 13) ∈ ({8, 11, 12} : Finset (Fin 13)) ∧ (11 : Fin 13) ∈ ({8, 11, 12} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `2`. -/

theorem k4Hyper2Core_anchor_5 :
    (k4Hyper2Labels 7 + k4Hyper2Labels 10 = 6 ∧ ((6 : Fin 13) - k4Hyper2Labels 1 = k4Hyper2Labels 9 ∧ (1 : Fin 13) ∈ ({1, 8, 9} : Finset (Fin 13)) ∧ (9 : Fin 13) ∈ ({1, 8, 9} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `2`. -/

theorem k4Hyper2Core_anchor_6 :
    (k4Hyper2Labels 11 + k4Hyper2Labels 12 = 5 ∧ ((5 : Fin 13) - k4Hyper2Labels 8 = k4Hyper2Labels 7 ∧ (8 : Fin 13) ∈ ({2, 7, 8} : Finset (Fin 13)) ∧ (7 : Fin 13) ∈ ({2, 7, 8} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `2`. -/

theorem k4Hyper2Core_anchor_7 :
    (k4Hyper2Labels 3 + k4Hyper2Labels 11 = 0 ∧ ((0 : Fin 13) - k4Hyper2Labels 7 = k4Hyper2Labels 0 ∧ (7 : Fin 13) ∈ ({0, 5, 7} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 5, 7} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `2`. -/

theorem k4Hyper2Core_properColors :
    ((11 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (4 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (9 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (5 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (5 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (5 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (0 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `3`. -/

def k4Hyper3Labels (v : Fin 13) : Fin 13 :=
  ![4, 1, 11, 12, 8, 9, 6, 2, 5, 3, 10, 7, 0] v

theorem k4Hyper3Labels_injective : Function.Injective k4Hyper3Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `3`. -/

theorem k4Hyper3Core_anchor_0 :
    (k4Hyper3Labels 1 + k4Hyper3Labels 2 = 12 ∧ ((12 : Fin 13) - k4Hyper3Labels 0 = k4Hyper3Labels 4 ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (4 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `3`. -/

theorem k4Hyper3Core_anchor_1 :
    (k4Hyper3Labels 0 + k4Hyper3Labels 3 = 3 ∧ (3 : Fin 13) - k4Hyper3Labels 4 = k4Hyper3Labels 4) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `3`. -/

theorem k4Hyper3Core_anchor_2 :
    (k4Hyper3Labels 1 + k4Hyper3Labels 5 = 10 ∧ ((10 : Fin 13) - k4Hyper3Labels 3 = k4Hyper3Labels 2 ∧ (3 : Fin 13) ∈ ({2, 3, 7} : Finset (Fin 13)) ∧ (2 : Fin 13) ∈ ({2, 3, 7} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `3`. -/

theorem k4Hyper3Core_anchor_3 :
    (k4Hyper3Labels 0 + k4Hyper3Labels 9 = 7 ∧ ((7 : Fin 13) - k4Hyper3Labels 6 = k4Hyper3Labels 1 ∧ (6 : Fin 13) ∈ ({1, 4, 6} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 4, 6} : Finset (Fin 13)))) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `3`. -/

theorem k4Hyper3Core_anchor_4 :
    (k4Hyper3Labels 2 + k4Hyper3Labels 9 = 1 ∧ ((1 : Fin 13) - k4Hyper3Labels 12 = k4Hyper3Labels 1 ∧ (12 : Fin 13) ∈ ({1, 10, 12} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 10, 12} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `3`. -/

theorem k4Hyper3Core_anchor_5 :
    (k4Hyper3Labels 2 + k4Hyper3Labels 7 = 0 ∧ ((0 : Fin 13) - k4Hyper3Labels 3 = k4Hyper3Labels 1 ∧ (3 : Fin 13) ∈ ({1, 3, 5} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 3, 5} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `3`. -/

theorem k4Hyper3Core_anchor_6 :
    (k4Hyper3Labels 1 + k4Hyper3Labels 10 = 11 ∧ ((11 : Fin 13) - k4Hyper3Labels 12 = k4Hyper3Labels 2 ∧ (12 : Fin 13) ∈ ({2, 9, 12} : Finset (Fin 13)) ∧ (2 : Fin 13) ∈ ({2, 9, 12} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `3`. -/

theorem k4Hyper3Core_anchor_7 :
    (k4Hyper3Labels 4 + k4Hyper3Labels 6 = 1 ∧ ((1 : Fin 13) - k4Hyper3Labels 1 = k4Hyper3Labels 12 ∧ (1 : Fin 13) ∈ ({1, 10, 12} : Finset (Fin 13)) ∧ (12 : Fin 13) ∈ ({1, 10, 12} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `3`. -/

theorem k4Hyper3Core_properColors :
    ((12 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (1 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `4`. -/

def k4Hyper4Labels (v : Fin 13) : Fin 13 :=
  ![5, 10, 0, 3, 6, 4, 7, 2, 9, 1, 12, 11, 8] v

theorem k4Hyper4Labels_injective : Function.Injective k4Hyper4Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `4`. -/

theorem k4Hyper4Core_anchor_0 :
    (k4Hyper4Labels 1 + k4Hyper4Labels 2 = 10 ∧ (10 : Fin 13) - k4Hyper4Labels 0 = k4Hyper4Labels 0) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `4`. -/

theorem k4Hyper4Core_anchor_1 :
    (k4Hyper4Labels 3 + k4Hyper4Labels 4 = 9 ∧ ((9 : Fin 13) - k4Hyper4Labels 0 = k4Hyper4Labels 5 ∧ (0 : Fin 13) ∈ ({0, 5, 6} : Finset (Fin 13)) ∧ (5 : Fin 13) ∈ ({0, 5, 6} : Finset (Fin 13)))) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `4`. -/

theorem k4Hyper4Core_anchor_2 :
    (k4Hyper4Labels 5 + k4Hyper4Labels 6 = 11 ∧ ((11 : Fin 13) - k4Hyper4Labels 0 = k4Hyper4Labels 4 ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (4 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `4`. -/

theorem k4Hyper4Core_anchor_3 :
    (k4Hyper4Labels 3 + k4Hyper4Labels 9 = 4 ∧ ((4 : Fin 13) - k4Hyper4Labels 1 = k4Hyper4Labels 6 ∧ (1 : Fin 13) ∈ ({1, 4, 6} : Finset (Fin 13)) ∧ (6 : Fin 13) ∈ ({1, 4, 6} : Finset (Fin 13)))) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `4`. -/

theorem k4Hyper4Core_anchor_4 :
    (k4Hyper4Labels 4 + k4Hyper4Labels 6 = 0 ∧ ((0 : Fin 13) - k4Hyper4Labels 1 = k4Hyper4Labels 3 ∧ (1 : Fin 13) ∈ ({1, 3, 9} : Finset (Fin 13)) ∧ (3 : Fin 13) ∈ ({1, 3, 9} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `4`. -/

theorem k4Hyper4Core_anchor_5 :
    (k4Hyper4Labels 1 + k4Hyper4Labels 12 = 5 ∧ ((5 : Fin 13) - k4Hyper4Labels 11 = k4Hyper4Labels 6 ∧ (11 : Fin 13) ∈ ({6, 9, 11} : Finset (Fin 13)) ∧ (6 : Fin 13) ∈ ({6, 9, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `4`. -/

theorem k4Hyper4Core_anchor_6 :
    (k4Hyper4Labels 6 + k4Hyper4Labels 10 = 6 ∧ ((6 : Fin 13) - k4Hyper4Labels 12 = k4Hyper4Labels 11 ∧ (12 : Fin 13) ∈ ({1, 11, 12} : Finset (Fin 13)) ∧ (11 : Fin 13) ∈ ({1, 11, 12} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `4`. -/

theorem k4Hyper4Core_anchor_7 :
    (k4Hyper4Labels 6 + k4Hyper4Labels 9 = 8 ∧ ((8 : Fin 13) - k4Hyper4Labels 11 = k4Hyper4Labels 1 ∧ (11 : Fin 13) ∈ ({1, 11, 12} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 11, 12} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `4`. -/

theorem k4Hyper4Core_properColors :
    ((10 : Fin 13) ≠ (9 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (4 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (5 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (4 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (8 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (5 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (8 : Fin 13))
    ∧ ((0 : Fin 13) ≠ (5 : Fin 13))
    ∧ ((0 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((0 : Fin 13) ≠ (8 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (8 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (8 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `5`. -/

def k4Hyper5Labels (v : Fin 13) : Fin 13 :=
  ![10, 5, 6, 0, 8, 11, 4, 3, 12, 2, 9, 7, 1] v

theorem k4Hyper5Labels_injective : Function.Injective k4Hyper5Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `5`. -/

theorem k4Hyper5Core_anchor_0 :
    (k4Hyper5Labels 0 + k4Hyper5Labels 1 = 2 ∧ ((2 : Fin 13) - k4Hyper5Labels 2 = k4Hyper5Labels 10 ∧ (2 : Fin 13) ∈ ({2, 10, 11} : Finset (Fin 13)) ∧ (10 : Fin 13) ∈ ({2, 10, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `5`. -/

theorem k4Hyper5Core_anchor_1 :
    (k4Hyper5Labels 0 + k4Hyper5Labels 4 = 5 ∧ ((5 : Fin 13) - k4Hyper5Labels 3 = k4Hyper5Labels 1 ∧ (3 : Fin 13) ∈ ({1, 3, 5} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 3, 5} : Finset (Fin 13)))) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `5`. -/

theorem k4Hyper5Core_anchor_2 :
    (k4Hyper5Labels 3 + k4Hyper5Labels 5 = 11 ∧ ((11 : Fin 13) - k4Hyper5Labels 1 = k4Hyper5Labels 2 ∧ (1 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (2 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `5`. -/

theorem k4Hyper5Core_anchor_3 :
    (k4Hyper5Labels 2 + k4Hyper5Labels 9 = 8 ∧ (8 : Fin 13) - k4Hyper5Labels 6 = k4Hyper5Labels 6) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `5`. -/

theorem k4Hyper5Core_anchor_4 :
    (k4Hyper5Labels 10 + k4Hyper5Labels 11 = 3 ∧ ((3 : Fin 13) - k4Hyper5Labels 2 = k4Hyper5Labels 0 ∧ (2 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `5`. -/

theorem k4Hyper5Core_anchor_5 :
    (k4Hyper5Labels 0 + k4Hyper5Labels 6 = 1 ∧ ((1 : Fin 13) - k4Hyper5Labels 10 = k4Hyper5Labels 1 ∧ (10 : Fin 13) ∈ ({1, 4, 10} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 4, 10} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `5`. -/

theorem k4Hyper5Core_anchor_6 :
    (k4Hyper5Labels 5 + k4Hyper5Labels 12 = 12 ∧ (12 : Fin 13) - k4Hyper5Labels 2 = k4Hyper5Labels 2) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `5`. -/

theorem k4Hyper5Core_anchor_7 :
    (k4Hyper5Labels 1 + k4Hyper5Labels 4 = 0 ∧ ((0 : Fin 13) - k4Hyper5Labels 10 = k4Hyper5Labels 6 ∧ (10 : Fin 13) ∈ ({0, 6, 10} : Finset (Fin 13)) ∧ (6 : Fin 13) ∈ ({0, 6, 10} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `5`. -/

theorem k4Hyper5Core_properColors :
    ((2 : Fin 13) ≠ (5 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (8 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (0 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `6`. -/

def k4Hyper6Labels (v : Fin 13) : Fin 13 :=
  ![8, 0, 5, 10, 2, 9, 11, 4, 12, 7, 1, 3, 6] v

theorem k4Hyper6Labels_injective : Function.Injective k4Hyper6Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `6`. -/

theorem k4Hyper6Core_anchor_0 :
    (k4Hyper6Labels 1 + k4Hyper6Labels 2 = 5 ∧ ((5 : Fin 13) - k4Hyper6Labels 0 = k4Hyper6Labels 3 ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (3 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `6`. -/

theorem k4Hyper6Core_anchor_1 :
    (k4Hyper6Labels 3 + k4Hyper6Labels 4 = 12 ∧ ((12 : Fin 13) - k4Hyper6Labels 0 = k4Hyper6Labels 7 ∧ (0 : Fin 13) ∈ ({0, 7, 12} : Finset (Fin 13)) ∧ (7 : Fin 13) ∈ ({0, 7, 12} : Finset (Fin 13)))) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `6`. -/

theorem k4Hyper6Core_anchor_2 :
    (k4Hyper6Labels 7 + k4Hyper6Labels 9 = 11 ∧ (11 : Fin 13) - k4Hyper6Labels 8 = k4Hyper6Labels 8) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `6`. -/

theorem k4Hyper6Core_anchor_3 :
    (k4Hyper6Labels 10 + k4Hyper6Labels 11 = 4 ∧ ((4 : Fin 13) - k4Hyper6Labels 7 = k4Hyper6Labels 1 ∧ (7 : Fin 13) ∈ ({1, 3, 7} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 3, 7} : Finset (Fin 13)))) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `6`. -/

theorem k4Hyper6Core_anchor_4 :
    (k4Hyper6Labels 1 + k4Hyper6Labels 3 = 10 ∧ ((10 : Fin 13) - k4Hyper6Labels 7 = k4Hyper6Labels 12 ∧ (7 : Fin 13) ∈ ({0, 7, 12} : Finset (Fin 13)) ∧ (12 : Fin 13) ∈ ({0, 7, 12} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `6`. -/

theorem k4Hyper6Core_anchor_5 :
    (k4Hyper6Labels 3 + k4Hyper6Labels 11 = 0 ∧ ((0 : Fin 13) - k4Hyper6Labels 2 = k4Hyper6Labels 0 ∧ (2 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `6`. -/

theorem k4Hyper6Core_anchor_6 :
    (k4Hyper6Labels 1 + k4Hyper6Labels 9 = 7 ∧ ((7 : Fin 13) - k4Hyper6Labels 11 = k4Hyper6Labels 7 ∧ (11 : Fin 13) ∈ ({7, 10, 11} : Finset (Fin 13)) ∧ (7 : Fin 13) ∈ ({7, 10, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `6`. -/

theorem k4Hyper6Core_anchor_7 :
    (k4Hyper6Labels 0 + k4Hyper6Labels 12 = 1 ∧ ((1 : Fin 13) - k4Hyper6Labels 7 = k4Hyper6Labels 3 ∧ (7 : Fin 13) ∈ ({1, 3, 7} : Finset (Fin 13)) ∧ (3 : Fin 13) ∈ ({1, 3, 7} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `6`. -/

theorem k4Hyper6Core_properColors :
    ((5 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (4 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((0 : Fin 13) ≠ (7 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `7`. -/

def k4Hyper7Labels (v : Fin 13) : Fin 13 :=
  ![10, 7, 0, 11, 3, 12, 4, 6, 2, 9, 1, 5, 8] v

theorem k4Hyper7Labels_injective : Function.Injective k4Hyper7Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `7`. -/

theorem k4Hyper7Core_anchor_0 :
    (k4Hyper7Labels 1 + k4Hyper7Labels 2 = 7 ∧ (7 : Fin 13) - k4Hyper7Labels 0 = k4Hyper7Labels 0) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `7`. -/

theorem k4Hyper7Core_anchor_1 :
    (k4Hyper7Labels 5 + k4Hyper7Labels 6 = 3 ∧ ((3 : Fin 13) - k4Hyper7Labels 0 = k4Hyper7Labels 7 ∧ (0 : Fin 13) ∈ ({0, 7, 8} : Finset (Fin 13)) ∧ (7 : Fin 13) ∈ ({0, 7, 8} : Finset (Fin 13)))) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `7`. -/

theorem k4Hyper7Core_anchor_2 :
    (k4Hyper7Labels 0 + k4Hyper7Labels 8 = 12 ∧ (12 : Fin 13) - k4Hyper7Labels 7 = k4Hyper7Labels 7) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `7`. -/

theorem k4Hyper7Core_anchor_3 :
    (k4Hyper7Labels 1 + k4Hyper7Labels 3 = 5 ∧ (5 : Fin 13) - k4Hyper7Labels 9 = k4Hyper7Labels 9) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `7`. -/

theorem k4Hyper7Core_anchor_4 :
    (k4Hyper7Labels 1 + k4Hyper7Labels 5 = 6 ∧ (6 : Fin 13) - k4Hyper7Labels 4 = k4Hyper7Labels 4) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `7`. -/

theorem k4Hyper7Core_anchor_5 :
    (k4Hyper7Labels 7 + k4Hyper7Labels 9 = 2 ∧ (2 : Fin 13) - k4Hyper7Labels 10 = k4Hyper7Labels 10) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `7`. -/

theorem k4Hyper7Core_anchor_6 :
    (k4Hyper7Labels 6 + k4Hyper7Labels 7 = 10 ∧ ((10 : Fin 13) - k4Hyper7Labels 1 = k4Hyper7Labels 4 ∧ (1 : Fin 13) ∈ ({1, 4, 5} : Finset (Fin 13)) ∧ (4 : Fin 13) ∈ ({1, 4, 5} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `7`. -/

theorem k4Hyper7Core_anchor_7 :
    (k4Hyper7Labels 5 + k4Hyper7Labels 12 = 7 ∧ ((7 : Fin 13) - k4Hyper7Labels 7 = k4Hyper7Labels 10 ∧ (7 : Fin 13) ∈ ({7, 9, 10} : Finset (Fin 13)) ∧ (10 : Fin 13) ∈ ({7, 9, 10} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `7`. -/

theorem k4Hyper7Core_properColors :
    ((7 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (5 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (2 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (2 : Fin 13))
    ∧ ((5 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (7 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `8`. -/

def k4Hyper8Labels (v : Fin 13) : Fin 13 :=
  ![9, 11, 5, 4, 12, 7, 10, 0, 2, 3, 6, 1, 8] v

theorem k4Hyper8Labels_injective : Function.Injective k4Hyper8Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `8`. -/

theorem k4Hyper8Core_anchor_0 :
    (k4Hyper8Labels 1 + k4Hyper8Labels 2 = 3 ∧ ((3 : Fin 13) - k4Hyper8Labels 0 = k4Hyper8Labels 5 ∧ (0 : Fin 13) ∈ ({0, 5, 6} : Finset (Fin 13)) ∧ (5 : Fin 13) ∈ ({0, 5, 6} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `8`. -/

theorem k4Hyper8Core_anchor_1 :
    (k4Hyper8Labels 0 + k4Hyper8Labels 4 = 8 ∧ (8 : Fin 13) - k4Hyper8Labels 3 = k4Hyper8Labels 3) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `8`. -/

theorem k4Hyper8Core_anchor_2 :
    (k4Hyper8Labels 0 + k4Hyper8Labels 6 = 6 ∧ ((6 : Fin 13) - k4Hyper8Labels 5 = k4Hyper8Labels 4 ∧ (5 : Fin 13) ∈ ({4, 5, 8} : Finset (Fin 13)) ∧ (4 : Fin 13) ∈ ({4, 5, 8} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `8`. -/

theorem k4Hyper8Core_anchor_3 :
    (k4Hyper8Labels 0 + k4Hyper8Labels 7 = 9 ∧ ((9 : Fin 13) - k4Hyper8Labels 8 = k4Hyper8Labels 5 ∧ (8 : Fin 13) ∈ ({4, 5, 8} : Finset (Fin 13)) ∧ (5 : Fin 13) ∈ ({4, 5, 8} : Finset (Fin 13)))) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `8`. -/

theorem k4Hyper8Core_anchor_4 :
    (k4Hyper8Labels 3 + k4Hyper8Labels 9 = 7 ∧ ((7 : Fin 13) - k4Hyper8Labels 1 = k4Hyper8Labels 0 ∧ (1 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `8`. -/

theorem k4Hyper8Core_anchor_5 :
    (k4Hyper8Labels 5 + k4Hyper8Labels 10 = 0 ∧ ((0 : Fin 13) - k4Hyper8Labels 3 = k4Hyper8Labels 0 ∧ (3 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `8`. -/

theorem k4Hyper8Core_anchor_6 :
    (k4Hyper8Labels 1 + k4Hyper8Labels 7 = 11 ∧ (11 : Fin 13) - k4Hyper8Labels 4 = k4Hyper8Labels 4) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `8`. -/

theorem k4Hyper8Core_anchor_7 :
    (k4Hyper8Labels 4 + k4Hyper8Labels 8 = 1 ∧ (1 : Fin 13) - k4Hyper8Labels 5 = k4Hyper8Labels 5) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `8`. -/

theorem k4Hyper8Core_properColors :
    ((3 : Fin 13) ≠ (8 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (9 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (9 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (9 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((0 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (1 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `9`. -/

def k4Hyper9Labels (v : Fin 13) : Fin 13 :=
  ![1, 0, 7, 4, 3, 12, 5, 2, 11, 10, 9, 8, 6] v

theorem k4Hyper9Labels_injective : Function.Injective k4Hyper9Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `9`. -/

theorem k4Hyper9Core_anchor_0 :
    (k4Hyper9Labels 0 + k4Hyper9Labels 2 = 8 ∧ ((8 : Fin 13) - k4Hyper9Labels 1 = k4Hyper9Labels 11 ∧ (1 : Fin 13) ∈ ({1, 3, 11} : Finset (Fin 13)) ∧ (11 : Fin 13) ∈ ({1, 3, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `9`. -/

theorem k4Hyper9Core_anchor_1 :
    (k4Hyper9Labels 5 + k4Hyper9Labels 6 = 4 ∧ ((4 : Fin 13) - k4Hyper9Labels 1 = k4Hyper9Labels 3 ∧ (1 : Fin 13) ∈ ({1, 3, 11} : Finset (Fin 13)) ∧ (3 : Fin 13) ∈ ({1, 3, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `9`. -/

theorem k4Hyper9Core_anchor_2 :
    (k4Hyper9Labels 7 + k4Hyper9Labels 9 = 12 ∧ ((12 : Fin 13) - k4Hyper9Labels 5 = k4Hyper9Labels 1 ∧ (5 : Fin 13) ∈ ({1, 5, 6} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 5, 6} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `9`. -/

theorem k4Hyper9Core_anchor_3 :
    (k4Hyper9Labels 0 + k4Hyper9Labels 11 = 9 ∧ ((9 : Fin 13) - k4Hyper9Labels 10 = k4Hyper9Labels 1 ∧ (10 : Fin 13) ∈ ({1, 9, 10} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 9, 10} : Finset (Fin 13)))) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `9`. -/

theorem k4Hyper9Core_anchor_4 :
    (k4Hyper9Labels 1 + k4Hyper9Labels 9 = 10 ∧ ((10 : Fin 13) - k4Hyper9Labels 10 = k4Hyper9Labels 0 ∧ (10 : Fin 13) ∈ ({0, 10, 11} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 10, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `9`. -/

theorem k4Hyper9Core_anchor_5 :
    (k4Hyper9Labels 6 + k4Hyper9Labels 9 = 2 ∧ ((2 : Fin 13) - k4Hyper9Labels 12 = k4Hyper9Labels 10 ∧ (12 : Fin 13) ∈ ({7, 10, 12} : Finset (Fin 13)) ∧ (10 : Fin 13) ∈ ({7, 10, 12} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `9`. -/

theorem k4Hyper9Core_anchor_6 :
    (k4Hyper9Labels 3 + k4Hyper9Labels 11 = 12 ∧ ((12 : Fin 13) - k4Hyper9Labels 1 = k4Hyper9Labels 5 ∧ (1 : Fin 13) ∈ ({1, 5, 6} : Finset (Fin 13)) ∧ (5 : Fin 13) ∈ ({1, 5, 6} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `9`. -/

theorem k4Hyper9Core_anchor_7 :
    (k4Hyper9Labels 7 + k4Hyper9Labels 10 = 11 ∧ ((11 : Fin 13) - k4Hyper9Labels 12 = k4Hyper9Labels 6 ∧ (12 : Fin 13) ∈ ({6, 9, 12} : Finset (Fin 13)) ∧ (6 : Fin 13) ∈ ({6, 9, 12} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `9`. -/

theorem k4Hyper9Core_properColors :
    ((8 : Fin 13) ≠ (4 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (9 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (2 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (2 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((9 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (2 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (11 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `10`. -/

def k4Hyper10Labels (v : Fin 13) : Fin 13 :=
  ![1, 11, 5, 3, 9, 6, 4, 2, 0, 8, 7, 10, 12] v

theorem k4Hyper10Labels_injective : Function.Injective k4Hyper10Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `10`. -/

theorem k4Hyper10Core_anchor_0 :
    (k4Hyper10Labels 1 + k4Hyper10Labels 2 = 3 ∧ ((3 : Fin 13) - k4Hyper10Labels 0 = k4Hyper10Labels 7 ∧ (0 : Fin 13) ∈ ({0, 7, 8} : Finset (Fin 13)) ∧ (7 : Fin 13) ∈ ({0, 7, 8} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `10`. -/

theorem k4Hyper10Core_anchor_1 :
    (k4Hyper10Labels 3 + k4Hyper10Labels 4 = 12 ∧ ((12 : Fin 13) - k4Hyper10Labels 0 = k4Hyper10Labels 1 ∧ (0 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `10`. -/

theorem k4Hyper10Core_anchor_2 :
    (k4Hyper10Labels 0 + k4Hyper10Labels 5 = 7 ∧ ((7 : Fin 13) - k4Hyper10Labels 6 = k4Hyper10Labels 3 ∧ (6 : Fin 13) ∈ ({3, 6, 10} : Finset (Fin 13)) ∧ (3 : Fin 13) ∈ ({3, 6, 10} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `10`. -/

theorem k4Hyper10Core_anchor_3 :
    (k4Hyper10Labels 7 + k4Hyper10Labels 8 = 2 ∧ (2 : Fin 13) - k4Hyper10Labels 0 = k4Hyper10Labels 0) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `10`. -/

theorem k4Hyper10Core_anchor_4 :
    (k4Hyper10Labels 2 + k4Hyper10Labels 5 = 11 ∧ ((11 : Fin 13) - k4Hyper10Labels 10 = k4Hyper10Labels 6 ∧ (10 : Fin 13) ∈ ({3, 6, 10} : Finset (Fin 13)) ∧ (6 : Fin 13) ∈ ({3, 6, 10} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `10`. -/

theorem k4Hyper10Core_anchor_5 :
    (k4Hyper10Labels 1 + k4Hyper10Labels 7 = 0 ∧ ((0 : Fin 13) - k4Hyper10Labels 5 = k4Hyper10Labels 10 ∧ (5 : Fin 13) ∈ ({2, 5, 10} : Finset (Fin 13)) ∧ (10 : Fin 13) ∈ ({2, 5, 10} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `10`. -/

theorem k4Hyper10Core_anchor_6 :
    (k4Hyper10Labels 3 + k4Hyper10Labels 10 = 10 ∧ ((10 : Fin 13) - k4Hyper10Labels 6 = k4Hyper10Labels 5 ∧ (6 : Fin 13) ∈ ({0, 5, 6} : Finset (Fin 13)) ∧ (5 : Fin 13) ∈ ({0, 5, 6} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `10`. -/

theorem k4Hyper10Core_anchor_7 :
    (k4Hyper10Labels 4 + k4Hyper10Labels 7 = 11 ∧ ((11 : Fin 13) - k4Hyper10Labels 6 = k4Hyper10Labels 10 ∧ (6 : Fin 13) ∈ ({3, 6, 10} : Finset (Fin 13)) ∧ (10 : Fin 13) ∈ ({3, 6, 10} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `10`. -/

theorem k4Hyper10Core_properColors :
    ((3 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (2 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (2 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (2 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((2 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (0 : Fin 13))
    ∧ ((11 : Fin 13) ≠ (10 : Fin 13))
    ∧ ((0 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((10 : Fin 13) ≠ (11 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `11`. -/

def k4Hyper11Labels (v : Fin 13) : Fin 13 :=
  ![1, 7, 12, 2, 3, 11, 5, 6, 10, 9, 0, 4, 8] v

theorem k4Hyper11Labels_injective : Function.Injective k4Hyper11Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `11`. -/

theorem k4Hyper11Core_anchor_0 :
    (k4Hyper11Labels 0 + k4Hyper11Labels 1 = 8 ∧ ((8 : Fin 13) - k4Hyper11Labels 2 = k4Hyper11Labels 9 ∧ (2 : Fin 13) ∈ ({2, 8, 9} : Finset (Fin 13)) ∧ (9 : Fin 13) ∈ ({2, 8, 9} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `11`. -/

theorem k4Hyper11Core_anchor_1 :
    (k4Hyper11Labels 0 + k4Hyper11Labels 4 = 4 ∧ (4 : Fin 13) - k4Hyper11Labels 3 = k4Hyper11Labels 3) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `11`. -/

theorem k4Hyper11Core_anchor_2 :
    (k4Hyper11Labels 5 + k4Hyper11Labels 6 = 3 ∧ ((3 : Fin 13) - k4Hyper11Labels 0 = k4Hyper11Labels 3 ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (3 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `11`. -/

theorem k4Hyper11Core_anchor_3 :
    (k4Hyper11Labels 0 + k4Hyper11Labels 7 = 7 ∧ (7 : Fin 13) - k4Hyper11Labels 8 = k4Hyper11Labels 8) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `11`. -/

theorem k4Hyper11Core_anchor_4 :
    (k4Hyper11Labels 1 + k4Hyper11Labels 9 = 3 ∧ ((3 : Fin 13) - k4Hyper11Labels 3 = k4Hyper11Labels 0 ∧ (3 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 3, 4} : Finset (Fin 13)))) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `11`. -/

theorem k4Hyper11Core_anchor_5 :
    (k4Hyper11Labels 4 + k4Hyper11Labels 5 = 1 ∧ (1 : Fin 13) - k4Hyper11Labels 1 = k4Hyper11Labels 1) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `11`. -/

theorem k4Hyper11Core_anchor_6 :
    (k4Hyper11Labels 8 + k4Hyper11Labels 9 = 6 ∧ ((6 : Fin 13) - k4Hyper11Labels 2 = k4Hyper11Labels 1 ∧ (2 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `11`. -/

theorem k4Hyper11Core_anchor_7 :
    (k4Hyper11Labels 6 + k4Hyper11Labels 7 = 11 ∧ (11 : Fin 13) - k4Hyper11Labels 2 = k4Hyper11Labels 2) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `11`. -/

theorem k4Hyper11Core_properColors :
    ((8 : Fin 13) ≠ (4 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (3 : Fin 13))
    ∧ ((4 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (11 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (11 : Fin 13)) := by
  decide

/-- Extended injective labels for canonical K4 hypertype `12`. -/

def k4Hyper12Labels (v : Fin 13) : Fin 13 :=
  ![3, 12, 0, 1, 7, 5, 9, 6, 10, 4, 2, 8, 11] v

theorem k4Hyper12Labels_injective : Function.Injective k4Hyper12Labels := by
  decide

/-- Anchor `0` of canonical K4 hypertype `12`. -/

theorem k4Hyper12Core_anchor_0 :
    (k4Hyper12Labels 0 + k4Hyper12Labels 2 = 3 ∧ ((3 : Fin 13) - k4Hyper12Labels 1 = k4Hyper12Labels 9 ∧ (1 : Fin 13) ∈ ({1, 9, 11} : Finset (Fin 13)) ∧ (9 : Fin 13) ∈ ({1, 9, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `1` of canonical K4 hypertype `12`. -/

theorem k4Hyper12Core_anchor_1 :
    (k4Hyper12Labels 7 + k4Hyper12Labels 8 = 3 ∧ ((3 : Fin 13) - k4Hyper12Labels 9 = k4Hyper12Labels 1 ∧ (9 : Fin 13) ∈ ({1, 9, 11} : Finset (Fin 13)) ∧ (1 : Fin 13) ∈ ({1, 9, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `2` of canonical K4 hypertype `12`. -/

theorem k4Hyper12Core_anchor_2 :
    (k4Hyper12Labels 7 + k4Hyper12Labels 10 = 8 ∧ ((8 : Fin 13) - k4Hyper12Labels 11 = k4Hyper12Labels 2 ∧ (11 : Fin 13) ∈ ({2, 3, 11} : Finset (Fin 13)) ∧ (2 : Fin 13) ∈ ({2, 3, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `3` of canonical K4 hypertype `12`. -/

theorem k4Hyper12Core_anchor_3 :
    (k4Hyper12Labels 3 + k4Hyper12Labels 7 = 7 ∧ ((7 : Fin 13) - k4Hyper12Labels 1 = k4Hyper12Labels 11 ∧ (1 : Fin 13) ∈ ({1, 9, 11} : Finset (Fin 13)) ∧ (11 : Fin 13) ∈ ({1, 9, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `4` of canonical K4 hypertype `12`. -/

theorem k4Hyper12Core_anchor_4 :
    (k4Hyper12Labels 9 + k4Hyper12Labels 10 = 6 ∧ (6 : Fin 13) - k4Hyper12Labels 0 = k4Hyper12Labels 0) := by
  decide

/-- Anchor `5` of canonical K4 hypertype `12`. -/

theorem k4Hyper12Core_anchor_5 :
    (k4Hyper12Labels 2 + k4Hyper12Labels 3 = 1 ∧ ((1 : Fin 13) - k4Hyper12Labels 11 = k4Hyper12Labels 7 ∧ (11 : Fin 13) ∈ ({7, 10, 11} : Finset (Fin 13)) ∧ (7 : Fin 13) ∈ ({7, 10, 11} : Finset (Fin 13)))) := by
  decide

/-- Anchor `6` of canonical K4 hypertype `12`. -/

theorem k4Hyper12Core_anchor_6 :
    (k4Hyper12Labels 9 + k4Hyper12Labels 11 = 12 ∧ ((12 : Fin 13) - k4Hyper12Labels 1 = k4Hyper12Labels 2 ∧ (1 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)) ∧ (2 : Fin 13) ∈ ({0, 1, 2} : Finset (Fin 13)))) := by
  decide

/-- Anchor `7` of canonical K4 hypertype `12`. -/

theorem k4Hyper12Core_anchor_7 :
    (k4Hyper12Labels 2 + k4Hyper12Labels 4 = 7 ∧ ((7 : Fin 13) - k4Hyper12Labels 9 = k4Hyper12Labels 0 ∧ (9 : Fin 13) ∈ ({0, 9, 10} : Finset (Fin 13)) ∧ (0 : Fin 13) ∈ ({0, 9, 10} : Finset (Fin 13)))) := by
  decide

/-- Proper color separation on intersecting canonical blocks of K4 hypertype `12`. -/

theorem k4Hyper12Core_properColors :
    ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (8 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((3 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (6 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((8 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (1 : Fin 13))
    ∧ ((7 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((6 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (12 : Fin 13))
    ∧ ((1 : Fin 13) ≠ (7 : Fin 13))
    ∧ ((12 : Fin 13) ≠ (7 : Fin 13)) := by
  decide

#print axioms nonstarCoreCoeff_injective
#print axioms nonstarCoreLabel_injective
#print axioms nonstarCoreColor_injective
#print axioms nonstarCore_crossShieldEquations

#print axioms exists_coloring_of_cyclicCoveredSafe_largeColors
#print axioms exists_coloring_of_apexAnchoredRoundRobinColoring
#print axioms cyclic_pair_color_proper
#print axioms labeled_pair_color_proper
#print axioms exists_zmod_coloring_of_generalizedSafeListColoring
#print axioms zmodBCFSignFaceObstruction
#print axioms zmodADEFSignFaceObstruction1
#print axioms zmodADEFSignFaceObstruction2
#print axioms injective_update_leaf
#print axioms leaf_extension_ap
#print axioms leaf_protected_color_not_reduced_safe
#print axioms leaf_safe_color_one_of_three

end LowcliqueCyclicRoundRobinGlue
