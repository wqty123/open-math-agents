import LowcliqueColorableMasterSplit

/-!
# Local classification at a high-pair-degree vertex

In the five-colorable lane, the H4 negative hypothesis produces a vertex `v` with at least
eight pair blocks in the peeled core.  In the complete ambient linear family this leaves room
for at most two large blocks through `v`.  This file packages the exact arithmetic trichotomy.
-/

namespace LowcliqueHighPairLocalCases

open Finset
open scoped Classical
open LowcliqueColorableMasterSplit

/-- Number of pair blocks through `v` in the complete family. -/
def pairDeg (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

/-- Large blocks through `v`. -/
def largeIncident (L : Finset (Finset (Fin 13))) (v : Fin 13) : Finset (Finset (Fin 13)) :=
  (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b

/-- Large-block replication at `v`. -/
def largeRep (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (largeIncident L v).card

/-- Number of partner vertices covered with `v` inside large blocks. -/
def largeExcess (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  ∑ B ∈ largeIncident L v, (B.card - 1)

/-- Arithmetic trichotomy at a high-pair vertex.  The possible exact pair-degrees are:
`r=0 ⇒ p=12`; `r=1 ⇒ p∈{8,9,10}` (according as the unique large block has size 5/4/3);
`r=2 ⇒ p=8` (and in fact both large blocks are triples). -/
theorem highPairDegree_local_cases
    (L S : Finset (Finset (Fin 13)))
    (hSL : S ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13}
    (hp : 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    (largeRep L v = 0 ∧ pairDeg L v = 12) ∨
    (largeRep L v = 1 ∧ 8 ≤ pairDeg L v ∧ pairDeg L v ≤ 10) ∨
    (largeRep L v = 2 ∧ pairDeg L v = 8) := by
  have hrep0 := largeReplication_le_two_of_pairDegree_ge_eight L S hSL hsize hlin hcov hp
  have hrep : largeRep L v ≤ 2 := by
    simpa [largeRep, largeIncident] using hrep0
  have hpSL : (S.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ pairDeg L v := by
    rw [pairDeg]
    apply Finset.card_le_card
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨hSL ha.1, ha.2⟩
  have hpL : 8 ≤ pairDeg L v := by omega
  have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
  have hid : pairDeg L v + largeExcess L v = 12 := by
    simpa [pairDeg, largeExcess, largeIncident] using hid0
  have hlower : 2 * largeRep L v ≤ largeExcess L v := by
    rw [largeExcess, largeRep]
    calc 2 * (largeIncident L v).card = ∑ _B ∈ largeIncident L v, 2 := by
          rw [Finset.sum_const]; simp [mul_comm]
      _ ≤ ∑ B ∈ largeIncident L v, (B.card - 1) := by
          apply Finset.sum_le_sum
          intro B hB
          have h3 : 3 ≤ B.card := by
            have h1 := (Finset.mem_filter.mp hB).1
            exact (Finset.mem_filter.mp h1).2
          omega
  have hupper : largeExcess L v ≤ 4 * largeRep L v := by
    rw [largeExcess, largeRep]
    calc ∑ B ∈ largeIncident L v, (B.card - 1) ≤ ∑ _B ∈ largeIncident L v, 4 := by
          apply Finset.sum_le_sum
          intro B hB
          have hBL : B ∈ L := by
            have h1 := (Finset.mem_filter.mp hB).1
            exact (Finset.mem_filter.mp h1).1
          have h5 := hle5 B hBL
          omega
      _ = 4 * (largeIncident L v).card := by
          rw [Finset.sum_const]; simp [mul_comm]
  have hcases : largeRep L v = 0 ∨ largeRep L v = 1 ∨ largeRep L v = 2 := by omega
  rcases hcases with hr | hr | hr
  · have hRempty : largeIncident L v = ∅ := Finset.card_eq_zero.mp hr
    have hw : largeExcess L v = 0 := by simp [largeExcess, hRempty]
    exact Or.inl ⟨hr, by omega⟩
  · exact Or.inr (Or.inl ⟨hr, by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨hr, by omega⟩)


/-- Pair-degree is controlled by large replication: every large block through `v` accounts
for at least two of the twelve partners of `v`. -/
theorem pairDeg_add_two_mul_largeRep_le_twelve
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    pairDeg L v + 2 * largeRep L v ≤ 12 := by
  have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
  have hid : pairDeg L v + largeExcess L v = 12 := by
    simpa [pairDeg, largeExcess, largeIncident] using hid0
  have hlower : 2 * largeRep L v ≤ largeExcess L v := by
    rw [largeExcess, largeRep]
    calc 2 * (largeIncident L v).card = ∑ _B ∈ largeIncident L v, 2 := by
          rw [Finset.sum_const]; simp [mul_comm]
      _ ≤ ∑ B ∈ largeIncident L v, (B.card - 1) := by
          apply Finset.sum_le_sum
          intro B hB
          have h3 : 3 ≤ B.card := by
            have h1 := (Finset.mem_filter.mp hB).1
            exact (Finset.mem_filter.mp h1).2
          omega
  omega

/-- Arithmetic list-slack inequality for a pair edge `{u,v}` when large blocks use at most
five colors.  Here `min 5 (r u + r v)` is the worst possible number of distinct large-block
colors forbidden at the two endpoints.  The inequality is exact in the low-replication range
and even stronger once `r u + r v ≥ 6`. -/
theorem pair_edge_five_color_slack_arithmetic
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (u v : Fin 13) :
    2 + pairDeg L u + pairDeg L v ≤
      2 * (13 - min 5 (largeRep L u + largeRep L v)) := by
  have hu := pairDeg_add_two_mul_largeRep_le_twelve L hsize hlin hcov u
  have hv := pairDeg_add_two_mul_largeRep_le_twelve L hsize hlin hcov v
  by_cases h : largeRep L u + largeRep L v ≤ 5
  · rw [min_eq_right h]
    omega
  · rw [min_eq_left (by omega : 5 ≤ largeRep L u + largeRep L v)]
    omega

/-- Refined arithmetic trichotomy, exposing the exact block sizes.  In the `r=1` case the
unique large block has size `3/4/5` exactly when `pairDeg=10/9/8`; in the `r=2` case both
incident large blocks are triples. -/
theorem highPairDegree_local_cases_refined
    (L S : Finset (Finset (Fin 13)))
    (hSL : S ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hle5 : ∀ a ∈ L, a.card ≤ 5)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13}
    (hp : 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    (largeRep L v = 0 ∧ pairDeg L v = 12) ∨
    (∃ B : Finset (Fin 13), largeIncident L v = {B} ∧
      ((B.card = 3 ∧ pairDeg L v = 10) ∨
       (B.card = 4 ∧ pairDeg L v = 9) ∨
       (B.card = 5 ∧ pairDeg L v = 8))) ∨
    (∃ B₁ B₂ : Finset (Fin 13), B₁ ≠ B₂ ∧ largeIncident L v = {B₁, B₂} ∧
      B₁.card = 3 ∧ B₂.card = 3 ∧ pairDeg L v = 8) := by
  have hbase := highPairDegree_local_cases L S hSL hsize hle5 hlin hcov hp
  have hid0 := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
  have hid : pairDeg L v + largeExcess L v = 12 := by
    simpa [pairDeg, largeExcess, largeIncident] using hid0
  rcases hbase with h0 | h1 | h2
  · exact Or.inl h0
  · right; left
    obtain ⟨hr1, hp8, hp10⟩ := h1
    obtain ⟨B, hR⟩ := Finset.card_eq_one.mp hr1
    refine ⟨B, hR, ?_⟩
    have hBmem : B ∈ largeIncident L v := by simp [hR]
    have hBL : B ∈ L := by
      have h1 := (Finset.mem_filter.mp hBmem).1
      exact (Finset.mem_filter.mp h1).1
    have hB3 : 3 ≤ B.card := by
      have h1 := (Finset.mem_filter.mp hBmem).1
      exact (Finset.mem_filter.mp h1).2
    have hB5 : B.card ≤ 5 := hle5 B hBL
    have hw : largeExcess L v = B.card - 1 := by simp [largeExcess, hR]
    have hc : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
    rcases hc with h3 | h4 | h5
    · exact Or.inl ⟨h3, by omega⟩
    · exact Or.inr (Or.inl ⟨h4, by omega⟩)
    · exact Or.inr (Or.inr ⟨h5, by omega⟩)
  · right; right
    obtain ⟨hr2, hp8eq⟩ := h2
    obtain ⟨B₁, B₂, hne, hR⟩ := Finset.card_eq_two.mp hr2
    refine ⟨B₁, B₂, hne, hR, ?_, ?_, hp8eq⟩
    · have hBmem : B₁ ∈ largeIncident L v := by simp [hR]
      have hBL : B₁ ∈ L := by
        have h1 := (Finset.mem_filter.mp hBmem).1
        exact (Finset.mem_filter.mp h1).1
      have hB3 : 3 ≤ B₁.card := by
        have h1 := (Finset.mem_filter.mp hBmem).1
        exact (Finset.mem_filter.mp h1).2
      have hBmem2 : B₂ ∈ largeIncident L v := by simp [hR]
      have hB3₂ : 3 ≤ B₂.card := by
        have h1 := (Finset.mem_filter.mp hBmem2).1
        exact (Finset.mem_filter.mp h1).2
      have hw : largeExcess L v = (B₁.card - 1) + (B₂.card - 1) := by
        simp [largeExcess, hR, hne]
      omega
    · have hBmem : B₂ ∈ largeIncident L v := by simp [hR]
      have hB3 : 3 ≤ B₂.card := by
        have h1 := (Finset.mem_filter.mp hBmem).1
        exact (Finset.mem_filter.mp h1).2
      have hBmem1 : B₁ ∈ largeIncident L v := by simp [hR]
      have hB3₁ : 3 ≤ B₁.card := by
        have h1 := (Finset.mem_filter.mp hBmem1).1
        exact (Finset.mem_filter.mp h1).2
      have hw : largeExcess L v = (B₁.card - 1) + (B₂.card - 1) := by
        simp [largeExcess, hR, hne]
      omega


#print axioms pairDeg_add_two_mul_largeRep_le_twelve
#print axioms pair_edge_five_color_slack_arithmetic

#print axioms highPairDegree_local_cases_refined
#print axioms highPairDegree_local_cases

end LowcliqueHighPairLocalCases
