import Mathlib.Tactic
import LowcliqueHighPairLocalCases

/-!
# Missing-color accounting for high-pair colorable lanes

For a proper coloring of a complete linear family, the colors missing at a vertex are exactly
the colors not used on incident pair blocks.  Properness makes those incident pair-block colors
distinct, so the number of missing colors is determined entirely by the exact partner-counting
identity.  This is the arithmetic backbone of the missing-color/SDR reformulation.
-/

namespace LowcliqueMissingColor

open LowcliqueHighPairLocalCases
open LowcliqueColorableMasterSplit

/-- Pair blocks incident with `x`. -/
def incidentPairBlocks (L : Finset (Finset (Fin 13))) (x : Fin 13) :
    Finset (Finset (Fin 13)) :=
  L.filter fun e => e.card = 2 ∧ x ∈ e

/-- Colors missing at `x` in a coloring of the blocks, viewed as the complement of the colors
used on incident pair blocks. -/
def missingColors (c : Finset (Fin 13) → Fin 13)
    (L : Finset (Finset (Fin 13))) (x : Fin 13) : Finset (Fin 13) :=
  Finset.univ \ (incidentPairBlocks L x).image c

/-- In a proper coloring, incident pair blocks receive distinct colors, so the number of
missing colors at `x` is exactly `13 - pairDeg x`. -/
theorem missingColors_card_of_proper
    (c : Finset (Fin 13) → Fin 13)
    (L : Finset (Finset (Fin 13)))
    (hproper : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b)
    (x : Fin 13) :
    (missingColors c L x).card = 13 - pairDeg L x := by
  let I := incidentPairBlocks L x
  have hinj : Set.InjOn c (↑I : Set (Finset (Fin 13))) := by
    intro a ha b hb hab
    by_contra hne
    have haL : a ∈ L := (Finset.mem_filter.mp ha).1
    have hbL : b ∈ L := (Finset.mem_filter.mp hb).1
    have hxa : x ∈ a := (Finset.mem_filter.mp ha).2.2
    have hxb : x ∈ b := (Finset.mem_filter.mp hb).2.2
    have hmeet : (a ∩ b).Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxa, hxb⟩⟩
    exact hproper a haL b hbL hne hmeet hab
  have himage : (I.image c).card = I.card := Finset.card_image_of_injOn hinj
  have hsub : I.image c ⊆ Finset.univ := Finset.subset_univ _
  rw [missingColors, Finset.card_sdiff_of_subset hsub, himage]
  simp [I, incidentPairBlocks, pairDeg]

/-- Exact missing-color count: a vertex has one more missing color than its large-block excess
`Σ (|B|-1)`.  This is the finite arithmetic behind the missing-color transversal viewpoint. -/
theorem missingColors_card_eq_one_add_largeExcess_of_proper
    (c : Finset (Fin 13) → Fin 13)
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hproper : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b)
    (x : Fin 13) :
    (missingColors c L x).card = 1 + largeExcess L x := by
  have hmissing := missingColors_card_of_proper c L hproper x
  have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov x
  have hid : pairDeg L x + largeExcess L x = 12 := by
    simpa [pairDeg, largeExcess, largeIncident] using hid0
  omega


/-- Extend a proper pair-block coloring by assigning to every large block a color missing at
all of its vertices.  This is the exact semantic content of the missing-color/SDR interface:
large-large intersections are controlled by the large assignment, pair-pair intersections by
the pair coloring, and mixed intersections by missingness. -/
theorem exists_full_coloring_of_pair_coloring_and_missingColor_assignment
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (cpair clarge : Finset (Fin 13) → Fin 13)
    (hpairproper : ∀ a ∈ L, ∀ b ∈ L, a.card = 2 → b.card = 2 →
      a ≠ b → (a ∩ b).Nonempty → cpair a ≠ cpair b)
    (hlargeproper : ∀ a ∈ L, ∀ b ∈ L, 3 ≤ a.card → 3 ≤ b.card →
      a ≠ b → (a ∩ b).Nonempty → clarge a ≠ clarge b)
    (hmissing : ∀ B ∈ L, 3 ≤ B.card → ∀ x ∈ B,
      clarge B ∈ missingColors cpair L x) :
    ∃ c : Finset (Fin 13) → Fin 13,
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b := by
  classical
  use fun A => if 3 ≤ A.card then clarge A else cpair A
  intro a ha b hb hne hmeet
  change (if 3 ≤ a.card then clarge a else cpair a) ≠
    (if 3 ≤ b.card then clarge b else cpair b)
  by_cases ha3 : 3 ≤ a.card
  · by_cases hb3 : 3 ≤ b.card
    · rw [if_pos ha3, if_pos hb3]
      exact hlargeproper a ha b hb ha3 hb3 hne hmeet
    · rw [if_pos ha3, if_neg hb3]
      have hb2 : b.card = 2 := by
        have h2 := hsize b hb
        omega
      obtain ⟨x, hx⟩ := hmeet
      have hxa : x ∈ a := (Finset.mem_inter.mp hx).1
      have hxb : x ∈ b := (Finset.mem_inter.mp hx).2
      have hmiss := hmissing a ha ha3 x hxa
      have hbinc : b ∈ incidentPairBlocks L x := by
        rw [incidentPairBlocks, Finset.mem_filter]
        exact ⟨hb, hb2, hxb⟩
      have hmemimage : cpair b ∈ (incidentPairBlocks L x).image cpair :=
        Finset.mem_image_of_mem cpair hbinc
      have hnotmem : clarge a ∉ (incidentPairBlocks L x).image cpair := by
        have := hmiss
        rw [missingColors, Finset.mem_sdiff] at this
        exact this.2
      intro heq
      have : clarge a ∈ (incidentPairBlocks L x).image cpair := by
        rwa [heq]
      exact hnotmem this
  · have ha2 : a.card = 2 := by
      have h2 := hsize a ha
      omega
    by_cases hb3 : 3 ≤ b.card
    · rw [if_neg ha3, if_pos hb3]
      obtain ⟨x, hx⟩ := hmeet
      have hxa : x ∈ a := (Finset.mem_inter.mp hx).1
      have hxb : x ∈ b := (Finset.mem_inter.mp hx).2
      have hmiss := hmissing b hb hb3 x hxb
      have hainc : a ∈ incidentPairBlocks L x := by
        rw [incidentPairBlocks, Finset.mem_filter]
        exact ⟨ha, ha2, hxa⟩
      have hnotmem : clarge b ∉ (incidentPairBlocks L x).image cpair := by
        have := hmiss
        rw [missingColors, Finset.mem_sdiff] at this
        exact this.2
      have hmemimage : cpair a ∈ (incidentPairBlocks L x).image cpair :=
        Finset.mem_image_of_mem cpair hainc
      intro heq
      have : clarge b ∈ (incidentPairBlocks L x).image cpair := by
        rwa [← heq]
      exact hnotmem this
    · have hb2 : b.card = 2 := by
        have h2 := hsize b hb
        omega
      rw [if_neg ha3, if_neg hb3]
      exact hpairproper a ha b hb ha2 hb2 hne hmeet

#print axioms exists_full_coloring_of_pair_coloring_and_missingColor_assignment

#print axioms missingColors_card_of_proper
#print axioms missingColors_card_eq_one_add_largeExcess_of_proper

end LowcliqueMissingColor
