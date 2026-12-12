import LabeledCyclicRoundRobinGlue
import FiniteH4SupportSplitSharpened
import HighPairEdgeColorReduction

/-!
# Labeled round-robin structural endpoint

This file connects arbitrary vertex-labeled round-robin certificates to the sharpened high-pair
endpoint.  Unlike the earlier strong-low-matching route, no five-color palette compression or
Fournier argument is needed: a proper safe coloring of the large blocks directly extends to all
pair blocks by the cyclic rule.

The remaining mathematical content is exactly existence of `LabeledRoundRobinCertificate`.
-/

namespace LabeledRoundRobinEndpoint

open Finset
open scoped Classical
open CyclicPairColoringBackbone
open LowcliqueCyclicRoundRobinGlue
open LabeledCyclicRoundRobinGlue
open Order8LowcliqueOMAAdapter
open HighPairEdgeColorReduction
open FiniteH4SupportSplitSharpened
open LowcliqueCriticalOrHighPairDichotomy

/-- A labeled round-robin certificate for the large blocks of an exact cover.  `π` is the
vertex labeling, and `cl` assigns a proper safe round-robin color to every large block. -/
def LabeledRoundRobinCertificate (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ π : Fin 13 ≃ Fin 13, ∃ cl : Finset (Fin 13) → Fin 13,
    (∀ B ∈ largeBlocks L, labeledCyclicCoveredSafeColor π (largeBlocks L) B (cl B)) ∧
    ∀ A ∈ largeBlocks L, ∀ B ∈ largeBlocks L, A ≠ B → (A ∩ B).Nonempty → cl A ≠ cl B

theorem pair_sum_labelCycColor13 (π : Fin 13 ≃ Fin 13)
    {e : Finset (Fin 13)} (he : e.card = 2)
    {x y : Fin 13} (hx : x ∈ e) (hy : y ∈ e) (hxy : x ≠ y) :
    e.sum (fun v => π v) = labelCycColor13 π x y := by
  classical
  have heq := eq_pair_of_card_two_of_mem_of_mem he hxy hx hy
  rw [heq, Finset.sum_pair hxy]
  rfl

/-- Any labeled round-robin certificate yields the OMA proper coloring of the whole exact
cover, including its pair blocks. -/
theorem exists_coloring_of_labeledRoundRobinCertificate
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcert : LabeledRoundRobinCertificate L) :
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B := by
  classical
  obtain ⟨π, cl, hsafe, hlargeproper⟩ := hcert
  let cp : Finset (Fin 13) → Fin 13 := fun e => e.sum (fun v => π v)
  have hpair : ∀ e ∈ pairBlocks L, e.card = 2 := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  have hcp : ∀ e ∈ pairBlocks L, ∀ x ∈ e, ∀ y ∈ e, x ≠ y →
      cp e = labelCycColor13 π x y := by
    intro e he x hx y hy hxy
    exact pair_sum_labelCycColor13 π (hpair e he) hx hy hxy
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
  obtain ⟨c0, hc0⟩ := exists_coloring_of_labeledCyclicCoveredSafe_largeColors
    π (largeBlocks L) (pairBlocks L) cl cp hpair hcp hsafe hlargeproper hnotinside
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

/-- The remaining structural theorem in labeled round-robin form.  It uses the same hypotheses
as the sharpened high-pair endpoint, but its conclusion is the stronger explicit certificate. -/
def LabeledRoundRobinStructuralEndpoint : Prop :=
  ∀ L S : Finset (Finset (Fin 13)),
    IsH4PeeledCore L S →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, a.card ≤ 5) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    ((largeBlocks L).biUnion id).card = 13 →
    (finsetBlockIntersectionGraph (largeBlocks L)).Colorable 5 →
    (∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) →
    LabeledRoundRobinCertificate L

/-- The structural labeled round-robin theorem closes the sharpened high-pair endpoint. -/
theorem highPairColorableSupport13Endpoint_of_labeledRoundRobin
    (hrr : LabeledRoundRobinStructuralEndpoint) :
    HighPairColorableSupport13ColorableEndpoint := by
  intro L S hcore hsize hle5 hlin hcov hsupport13 hcolor hpv
  exact exists_coloring_of_labeledRoundRobinCertificate L hsize hle5 hlin
    (hrr L S hcore hsize hle5 hlin hcov hsupport13 hcolor hpv)

#print axioms exists_coloring_of_labeledRoundRobinCertificate
#print axioms highPairColorableSupport13Endpoint_of_labeledRoundRobin

end LabeledRoundRobinEndpoint
