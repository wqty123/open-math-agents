import FiniteH4SupportSplitSharpened
import HighPairEdgeColorReduction
import LowcliqueCriticalOrHighPairDichotomy

/-!
# Compatible pair-coloring endpoint

The labeled cyclic round-robin construction is stronger than necessary.  All the terminal
argument needs is a proper thirteen-coloring of the unordered pairs of vertices that is
compatible with the chosen large-block colors: if a pair has the color of a large block it
touches, then that pair is already covered inside some large block.

This file isolates that weaker purely combinatorial endpoint and proves the exact high-pair
bridge.  No cyclic arithmetic, vertex labeling, or algebraic factorization is required.
-/

namespace CompatiblePairColoringEndpoint

open Finset
open scoped Classical
open Order8LowcliqueOMAAdapter
open HighPairEdgeColorReduction
open FiniteH4SupportSplitSharpened
open LowcliqueCriticalOrHighPairDichotomy

/-- A compatible certificate: a proper pair coloring of all two-element vertex pairs, and a
proper coloring of the large blocks such that every pair whose color meets a large block is
covered inside some large block. -/
def CompatiblePairColoringCertificate (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ pc cl : Finset (Fin 13) → Fin 13,
    (∀ e : Finset (Fin 13), e.card = 2 →
      ∀ f : Finset (Fin 13), f.card = 2 → e ≠ f → (e ∩ f).Nonempty → pc e ≠ pc f) ∧
    (∀ A ∈ largeBlocks L, ∀ B ∈ largeBlocks L, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B) ∧
    ∀ B ∈ largeBlocks L, ∀ x ∈ B, ∀ y : Fin 13, x ≠ y →
      pc ({x, y} : Finset (Fin 13)) = cl B →
      ∃ D ∈ largeBlocks L, x ∈ D ∧ y ∈ D

/-- Generic compatible-pair glue.  Large colors and pair colors are merged directly; the
compatibility hypothesis is exactly what excludes large/pair conflicts. -/
theorem exists_coloring_on_large_union_pairs_of_compatible
    (L P : Finset (Finset (Fin 13)))
    (pc cl : Finset (Fin 13) → Fin 13)
    (hpair : ∀ e ∈ P, e.card = 2)
    (hpproper : ∀ e : Finset (Fin 13), e.card = 2 →
      ∀ f : Finset (Fin 13), f.card = 2 → e ≠ f → (e ∩ f).Nonempty → pc e ≠ pc f)
    (hlargeproper : ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B)
    (hcompat : ∀ B ∈ L, ∀ x ∈ B, ∀ y : Fin 13, x ≠ y →
      pc ({x, y} : Finset (Fin 13)) = cl B →
      ∃ D ∈ L, x ∈ D ∧ y ∈ D)
    (hnotinside : ∀ B ∈ L, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → {x, y} ∉ P) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L ∪ P, ∀ b ∈ L ∪ P, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  use fun a => if a ∈ L then cl a else pc a
  intro a ha b hb hne hmeet
  change (if a ∈ L then cl a else pc a) ≠ (if b ∈ L then cl b else pc b)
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
      have hb2 : b.card = 2 := hpair b hbP
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ b := by
        intro z hz
        simp at hz
        rcases hz with rfl | rfl
        · exact hxb
        · exact hyb
      have hxy2 : ({x, y} : Finset (Fin 13)).card = 2 := by simp [hyx.symm]
      have hbpair : b = ({x, y} : Finset (Fin 13)) := by
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      intro hcolors
      have hpccolor : pc ({x, y} : Finset (Fin 13)) = cl a := by
        rw [← hbpair]
        exact hcolors.symm
      obtain ⟨D, hDL, hxD, hyD⟩ := hcompat a haL x hxa y hyx.symm hpccolor
      have hnotinP : ({x, y} : Finset (Fin 13)) ∉ P := hnotinside D hDL x hxD y hyD hyx.symm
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
      have ha2 : a.card = 2 := hpair a haP
      have hsub : ({x, y} : Finset (Fin 13)) ⊆ a := by
        intro z hz
        simp at hz
        rcases hz with rfl | rfl
        · exact hxa
        · exact hya
      have hxy2 : ({x, y} : Finset (Fin 13)).card = 2 := by simp [hyx.symm]
      have hapair : a = ({x, y} : Finset (Fin 13)) := by
        exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
      intro hcolors
      have hpccolor : pc ({x, y} : Finset (Fin 13)) = cl b := by
        rw [← hapair]
        exact hcolors
      obtain ⟨D, hDL, hxD, hyD⟩ := hcompat b hbL x hxb y hyx.symm hpccolor
      have hnotinP : ({x, y} : Finset (Fin 13)) ∉ P := hnotinside D hDL x hxD y hyD hyx.symm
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
      exact hpproper a (hpair a haP) b (hpair b hbP) hne hmeet

/-- Any compatible pair-coloring certificate yields the OMA proper coloring of the full exact
cover, including its pair blocks. -/
theorem exists_coloring_of_compatiblePairColoringCertificate
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcert : CompatiblePairColoringCertificate L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨pc, cl, hpproper, hlargeproper0, hcompat0⟩ := hcert
  have hpair : ∀ e ∈ pairBlocks L, e.card = 2 := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hlargeproper : ∀ A ∈ largeBlocks L, ∀ B ∈ largeBlocks L, A ≠ B →
      (A ∩ B).Nonempty → cl A ≠ cl B := hlargeproper0
  have hcompat : ∀ B ∈ largeBlocks L, ∀ x ∈ B, ∀ y : Fin 13, x ≠ y →
      pc ({x, y} : Finset (Fin 13)) = cl B →
      ∃ D ∈ largeBlocks L, x ∈ D ∧ y ∈ D := hcompat0
  have hnotinside : ∀ B ∈ largeBlocks L, ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      ({x, y} : Finset (Fin 13)) ∉ pairBlocks L := by
    intro B hB x hx y hy hxy hp
    have hBL : B ∈ L := (Finset.mem_filter.mp hB).1
    have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
    have hpL : ({x, y} : Finset (Fin 13)) ∈ L := (Finset.mem_filter.mp hp).1
    have hp2 : ({x, y} : Finset (Fin 13)).card = 2 := (Finset.mem_filter.mp hp).2
    have hne : B ≠ ({x, y} : Finset (Fin 13)) := by
      intro h
      rw [h, hp2] at hB3
      omega
    have hcap := hlin B hBL ({x, y} : Finset (Fin 13)) hpL hne
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ B ∩ ({x, y} : Finset (Fin 13)) := by
      intro z hz
      simp at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hx, by simp⟩
      · exact Finset.mem_inter.mpr ⟨hy, by simp⟩
    have hcardxy : ({x, y} : Finset (Fin 13)).card = 2 := by simp [hxy]
    have hge : 2 ≤ (B ∩ ({x, y} : Finset (Fin 13))).card := by
      rw [← hcardxy]
      exact Finset.card_le_card hsub
    omega
  have hunion : largeBlocks L ∪ pairBlocks L = L := by
    ext a
    constructor
    · intro ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_filter.mp ha).1
    · intro ha
      by_cases h3 : 3 ≤ a.card
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨ha, h3⟩))
      · have h2 : a.card = 2 := by
          have hlo := hsize a ha
          have hhi := hle5 a ha
          omega
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨ha, h2⟩))
  obtain ⟨c0, hc0⟩ := exists_coloring_on_large_union_pairs_of_compatible
    (largeBlocks L) (pairBlocks L) pc cl hpair hpproper hlargeproper hcompat hnotinside
  refine ⟨fun A => c0 A.1, ?_⟩
  intro A B hne hinter
  have hAraw : A.1 ∈ largeBlocks L ∪ pairBlocks L := by
    rw [hunion]
    exact A.2
  have hBraw : B.1 ∈ largeBlocks L ∪ pairBlocks L := by
    rw [hunion]
    exact B.2
  have hneraw : A.1 ≠ B.1 := by
    intro h
    exact hne (Subtype.ext h)
  exact hc0 A.1 hAraw B.1 hBraw hneraw hinter

/-- The remaining structural theorem in compatible pair-coloring form.  This is strictly
weaker than the cyclic/labeled round-robin endpoint: any proper thirteen-edge-coloring of the
complete pair graph may be used. -/
def CompatiblePairColoringStructuralEndpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    CompatiblePairColoringCertificate L

/-- The compatible pair-coloring structural theorem closes the sharpened high-pair endpoint. -/
theorem highPairColorableSupport13Endpoint_of_compatiblePairColoring
    (hc : CompatiblePairColoringStructuralEndpoint) :
    HighPairColorableSupport13ColorableEndpoint := by
  intro L S hcore hsize hle5 hlin hcov hsupport13 hcolor hpv
  exact exists_coloring_of_compatiblePairColoringCertificate L hsize hle5 hlin
    (hc L S hcore hsize hle5 hlin hcov hsupport13 hcolor hpv)

#print axioms exists_coloring_on_large_union_pairs_of_compatible
#print axioms exists_coloring_of_compatiblePairColoringCertificate
#print axioms highPairColorableSupport13Endpoint_of_compatiblePairColoring

end CompatiblePairColoringEndpoint
