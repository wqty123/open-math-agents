import CyclicCoveredRoundRobinGlue

/-!
# Vertex-labelled cyclic round-robin glue

Computational certificates rarely use the identity labeling of the thirteen vertices.  This
file therefore generalizes the cyclic round-robin glue to an arbitrary vertex-labeling
permutation `π`.  A pair `{x,y}` receives color `π x + π y`; the partner of `x` in color class
`c` is the unique vertex whose label is `c - π x`.

The theorem at the end has the same geometric content as the unlabeled glue, but matches the
certificate data directly: injective vertex labels, safe large-block colors, and canonical
round-robin pair colors.
-/

namespace LabeledCyclicRoundRobinGlue

open Finset
open scoped Classical
open CyclicPairColoringBackbone
open LowcliqueCyclicRoundRobinGlue

/-- Round-robin color of a pair under vertex labeling `π`. -/
def labelCycColor13 (π : Fin 13 ≃ Fin 13) (x y : Fin 13) : Fin 13 := π x + π y

/-- Vertex whose label partners the label of `x` in round-robin color class `c`. -/
def labeledCyclicPartner13 (π : Fin 13 ≃ Fin 13) (c x : Fin 13) : Fin 13 :=
  π.symm (c - π x)

/-- A large block is safe for cyclic color `c` when every vertex either is its own partner or
is covered together with its partner by some large block. -/
def labeledCyclicCoveredSafeColor (π : Fin 13 ≃ Fin 13)
    (L : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) (c : Fin 13) : Prop :=
  ∀ x ∈ B, labeledCyclicPartner13 π c x = x ∨
    ∃ D ∈ L, x ∈ D ∧ labeledCyclicPartner13 π c x ∈ D

theorem labelCycColor13_val (π : Fin 13 ≃ Fin 13) (x y : Fin 13) :
    (labelCycColor13 π x y).val = ((π x).val + (π y).val) % 13 := by
  rw [labelCycColor13, Fin.val_add]

theorem labelCycColor13_partner (π : Fin 13 ≃ Fin 13) (c x : Fin 13) :
    labelCycColor13 π x (labeledCyclicPartner13 π c x) = c := by
  rw [labelCycColor13, labeledCyclicPartner13]
  rw [π.apply_symm_apply]
  omega

theorem labeledCyclicPartner13_involutive (π : Fin 13 ≃ Fin 13) (c x : Fin 13) :
    labeledCyclicPartner13 π c (labeledCyclicPartner13 π c x) = x := by
  rw [labeledCyclicPartner13, labeledCyclicPartner13]
  rw [π.apply_symm_apply]
  have h : c - (c - π x) = π x := by omega
  rw [h]
  exact π.left_inv x

/-- The labeled cyclic pair coloring is proper at each vertex. -/
theorem labelCycColor13_left_proper (π : Fin 13 ≃ Fin 13) (x y z : Fin 13) (hyz : y ≠ z) :
    labelCycColor13 π x y ≠ labelCycColor13 π x z := by
  intro h
  have hlabne : π y ≠ π z := fun hp => hyz (π.injective hp)
  have hneq := cycColor13_left_proper (π x) (π y) (π z) hlabne
  exact hneq h

/-- If pair edges are colored by the labeled cyclic rule, pair edges intersecting at a vertex
receive distinct colors. -/
theorem labeled_cyclic_pair_color_proper
    (π : Fin 13 ≃ Fin 13)
    (P : Finset (Finset (Fin 13))) (cp : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → cp e = labelCycColor13 π x y)
    {e f : Finset (Fin 13)} (heP : e ∈ P) (hfP : f ∈ P)
    (hef : e ≠ f) (hmeet : (e ∩ f).Nonempty) :
    cp e ≠ cp f := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  have hxe : x ∈ e := (Finset.mem_inter.mp hx).1
  have hxf : x ∈ f := (Finset.mem_inter.mp hx).2
  obtain ⟨y, hye, hyx⟩ := Finset.exists_mem_ne (by rw [hpair e heP]; norm_num) x
  obtain ⟨z, hzf, hzx⟩ := Finset.exists_mem_ne (by rw [hpair f hfP]; norm_num) x
  have hxe' : x ∈ e := hxe
  have hxf' : x ∈ f := hxf
  have hepair := eq_pair_of_card_two_of_mem_of_mem (hpair e heP) hyx.symm hxe' hye
  have hfpair := eq_pair_of_card_two_of_mem_of_mem (hpair f hfP) hzx.symm hxf' hzf
  have hyz : y ≠ z := by
    intro h
    subst z
    have : e = f := by rw [hepair, hfpair]
    exact hef this
  rw [hcp e heP x hxe' y hye hyx.symm, hcp f hfP x hxf' z hzf hzx.symm]
  exact labelCycColor13_left_proper π x y z hyz

/-- Labeled cyclic round-robin glue.  Given large blocks carrying pairwise proper safe cyclic
colors, and pair blocks carrying the labeled cyclic pair coloring, the combined large/pair
family is properly colored. -/
theorem exists_coloring_of_labeledCyclicCoveredSafe_largeColors
    (π : Fin 13 ≃ Fin 13)
    (L P : Finset (Finset (Fin 13)))
    (cl cp : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hcp : ∀ e ∈ P, ∀ x ∈ e, ∀ y ∈ e, x ≠ y → cp e = labelCycColor13 π x y)
    (hsafe : ∀ B ∈ L, labeledCyclicCoveredSafeColor π L B (cl B))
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
      have hcpb : cp b = labelCycColor13 π x y := hcp b hbP x hxb' y hyb hyx.symm
      have hycolor : labelCycColor13 π x y = cl a := by
        rw [← hcpb]
        exact hcolors.symm
      have hpartner : y = labeledCyclicPartner13 π (cl a) x := by
        have hp : labelCycColor13 π x y =
            labelCycColor13 π x (labeledCyclicPartner13 π (cl a) x) := by
          rw [hycolor, labelCycColor13_partner]
        by_cases hp2 : y = labeledCyclicPartner13 π (cl a) x
        · exact hp2
        · have hneproper := labelCycColor13_left_proper π x y
            (labeledCyclicPartner13 π (cl a) x) hp2
          exact False.elim (hneproper hp)
      have hpinside := hsafe a haL x hxa
      rcases hpinside with hloop | ⟨D, hDL, hxD, hpartnerD⟩
      · rw [hpartner, hloop] at hyx
        exact hyx rfl
      · have hyD : y ∈ D := by
          rw [← hpartner] at hpartnerD
          exact hpartnerD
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
      have hcpa : cp a = labelCycColor13 π x y := hcp a haP x hxa' y hya hyx.symm
      have hycolor : labelCycColor13 π x y = cl b := by
        rw [← hcpa]
        exact hcolors
      have hpartner : y = labeledCyclicPartner13 π (cl b) x := by
        have hp : labelCycColor13 π x y =
            labelCycColor13 π x (labeledCyclicPartner13 π (cl b) x) := by
          rw [hycolor, labelCycColor13_partner]
        by_cases hp2 : y = labeledCyclicPartner13 π (cl b) x
        · exact hp2
        · have hneproper := labelCycColor13_left_proper π x y
            (labeledCyclicPartner13 π (cl b) x) hp2
          exact False.elim (hneproper hp)
      have hpinside := hsafe b hbL x hxb
      rcases hpinside with hloop | ⟨D, hDL, hxD, hpartnerD⟩
      · rw [hpartner, hloop] at hyx
        exact hyx rfl
      · have hyD : y ∈ D := by
          rw [← hpartner] at hpartnerD
          exact hpartnerD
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
      exact labeled_cyclic_pair_color_proper π P cp hpair hcp haP hbP hne hmeet

#print axioms labelCycColor13_partner
#print axioms labeledCyclicPartner13_involutive
#print axioms exists_coloring_of_labeledCyclicCoveredSafe_largeColors

end LabeledCyclicRoundRobinGlue
