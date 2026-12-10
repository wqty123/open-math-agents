import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-!
# Master split for the five-colorable lowclique lane

In the reduced `Fin 13` H4 leaf, a proper five-coloring of the large-block intersection graph
would directly violate the negative packaged-coloring hypothesis whenever every vertex has at
most seven incident pair blocks in the peeled core `S`: the inequality is
`5 + pairDegree + 1 ≤ 13`.  Consequently, under that negative hypothesis every five-colorable
case must contain a vertex of pair-degree at least eight.
-/

namespace LowcliqueColorableMasterSplit

open Finset
open scoped Classical

/-- The H4 packaged-coloring existential, stated in exactly the reduced-leaf shape. -/
def H4PackagedColoringExists
    (L S : Finset (Finset (Fin 13))) : Prop :=
  ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    ∀ v : Fin 13, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 13

/-- A proper `k`-coloring of large blocks plus the arithmetic pair-degree bound
`k + pairDegree ≤ 12` everywhere gives the packaged-coloring witness forbidden by H4. -/
theorem h4PackagedColoringExists_of_colorable_pairDegree_bound
    (L S : Finset (Finset (Fin 13))) {k : ℕ}
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hdeg : ∀ v : Fin 13,
      k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12) :
    H4PackagedColoringExists L S := by
  refine ⟨k, c3, hc3, ?_⟩
  intro v
  have hv := hdeg v
  omega

/-- Contrapositive for a general `k`-coloring: some vertex must have color-plus-pair-degree
at least thirteen.  For `k=5` this is the pair-degree-eight master split; for smaller `k`
it is proportionally stronger. -/
theorem exists_pairDegree_colorSum_ge_thirteen_of_colorable_of_not_h4Packaged
    (L S : Finset (Finset (Fin 13))) {k : ℕ}
    (hneg : ¬ H4PackagedColoringExists L S)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ v : Fin 13, 13 ≤ k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  by_contra hnone
  push Not at hnone
  have hdeg : ∀ v : Fin 13,
      k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 12 := by
    intro v
    have hv := hnone v
    omega
  exact hneg (h4PackagedColoringExists_of_colorable_pairDegree_bound L S c3 hc3 hdeg)

/-- A proper five-coloring of large blocks plus the pair-degree cap `≤ 7` gives the
packaged-coloring witness forbidden by H4. -/
theorem h4PackagedColoringExists_of_fiveColorable_pairDegree_le_seven
    (L S : Finset (Finset (Fin 13)))
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hdeg : ∀ v : Fin 13,
      (S.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7) :
    H4PackagedColoringExists L S := by
  refine ⟨5, c3, hc3, ?_⟩
  intro v
  have hv := hdeg v
  omega

/-- Contrapositive master fact in the five-colorable lane: under the H4 negative hypothesis,
some vertex must have at least eight incident pair blocks in `S`. -/
theorem exists_pairDegree_ge_eight_of_fiveColorable_of_not_h4Packaged
    (L S : Finset (Finset (Fin 13)))
    (hneg : ¬ H4PackagedColoringExists L S)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  by_contra hnone
  push Not at hnone
  have hdeg : ∀ v : Fin 13,
      (S.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7 := by
    intro v
    have hv := hnone v
    omega
  exact hneg (h4PackagedColoringExists_of_fiveColorable_pairDegree_le_seven
    L S c3 hc3 hdeg)

/-- Boolean-free master dichotomy: either the large-block intersection graph has no proper
five-coloring (the critical-core lane), or the five-colorable lane contains a vertex whose
`S`-pair-degree is at least eight. -/
theorem noFiveColoring_or_exists_pairDegree_ge_eight
    (L S : Finset (Finset (Fin 13)))
    (hneg : ¬ H4PackagedColoringExists L S) :
    ¬ (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∨
    ∃ v : Fin 13, 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card := by
  by_cases h5 : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
    ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · obtain ⟨c3, hc3⟩ := h5
    exact Or.inr (exists_pairDegree_ge_eight_of_fiveColorable_of_not_h4Packaged
      L S hneg c3 hc3)
  · exact Or.inl h5


/-- Exact partner-counting identity at a vertex of a complete linear family on `Fin 13`:
every one of the twelve other vertices is paired with `v` either in a pair block or inside
exactly one larger block. -/
theorem pairDegree_add_large_excess_eq_twelve
    (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      ∑ B ∈ (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b), (B.card - 1) = 12 := by
  let Sv := L.filter (fun a => v ∈ a)
  have hpw : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun a => a.erase v) := by
    intro a ha b hb hab
    change Disjoint (a.erase v) (b.erase v)
    rw [Finset.disjoint_left]
    intro u hua hub
    obtain ⟨huv, hua'⟩ := Finset.mem_erase.mp hua
    obtain ⟨_, hub'⟩ := Finset.mem_erase.mp hub
    have hsub : ({v, u} : Finset (Fin 13)) ⊆ a ∩ b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      · exact Finset.mem_inter.mpr ⟨hua', hub'⟩
    have h2 : 2 ≤ (a ∩ b).card :=
      (Finset.card_pair huv.symm).symm ▸ Finset.card_le_card hsub
    have := hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab
    omega
  have hunion : Sv.biUnion (fun a => a.erase v) = Finset.univ.erase v := by
    ext u
    simp only [Finset.mem_biUnion, Sv, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨_, _, huv, _⟩; exact huv
    · intro huv
      obtain ⟨a, haL, hva, hua⟩ := hcov v u huv.symm
      exact ⟨a, ⟨haL, hva⟩, huv, hua⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_biUnion hpw, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin] at hcard
  have hcard12 : ∑ a ∈ Sv, (a.erase v).card = 12 := by omega
  have hsum_tot : ∑ a ∈ Sv, (a.card - 1) = 12 := by
    rw [← hcard12]
    refine Finset.sum_congr rfl fun a ha =>
      (Finset.card_erase_of_mem (Finset.mem_filter.mp ha).2).symm
  let S2 := (L.filter fun e => e.card = 2).filter fun e => v ∈ e
  let S3 := (L.filter fun b => 3 ≤ b.card).filter (fun b => v ∈ b)
  have hdisj : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have c1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    have c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
    omega
  have hu : S2 ∪ S3 = Sv := by
    ext a
    simp only [S2, S3, Sv, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨⟨haL, _⟩, hva⟩ | ⟨⟨haL, _⟩, hva⟩) <;> exact ⟨haL, hva⟩
    · rintro ⟨haL, hva⟩
      have h2 := hsize a haL
      by_cases hc : a.card = 2
      · exact Or.inl ⟨⟨haL, hc⟩, hva⟩
      · exact Or.inr ⟨⟨haL, by omega⟩, hva⟩
  rw [← hu, Finset.sum_union hdisj] at hsum_tot
  have hS2_sum : ∑ a ∈ S2, (a.card - 1) = S2.card := by
    calc ∑ a ∈ S2, (a.card - 1) = ∑ _a ∈ S2, 1 :=
          Finset.sum_congr rfl fun a ha => by
            have := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
            omega
      _ = S2.card := by simp
  rw [hS2_sum] at hsum_tot
  have hp2 : (L.filter fun e => e.card = 2 ∧ v ∈ e) = S2 := by
    ext a
    simp [S2, and_assoc]
  rw [hp2]
  exact hsum_tot

/-- High `S`-pair-degree forces large-block replication at most two.  The exact partner
identity is weighted by `block.card - 1`; since every large block contributes at least two
partners, eight or more pair blocks leave room for only two large blocks through `v`. -/
theorem largeReplication_le_two_of_pairDegree_ge_eight
    (L S : Finset (Finset (Fin 13)))
    (hSL : S ⊆ L)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v : Fin 13}
    (hp : 8 ≤ (S.filter fun e => e.card = 2 ∧ v ∈ e).card) :
    ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 := by
  let R := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hid := pairDegree_add_large_excess_eq_twelve L hsize hlin hcov v
  change (L.filter fun e => e.card = 2 ∧ v ∈ e).card + ∑ B ∈ R, (B.card - 1) = 12 at hid
  change R.card ≤ 2
  have hpSL : (S.filter fun e => e.card = 2 ∧ v ∈ e).card ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by
    apply Finset.card_le_card
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨hSL ha.1, ha.2⟩
  have hpL : 8 ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card := by omega
  have hterm : ∀ B ∈ R, 2 ≤ B.card - 1 := by
    intro B hB
    have h3 : 3 ≤ B.card := by
      have h1 := (Finset.mem_filter.mp hB).1
      exact (Finset.mem_filter.mp h1).2
    omega
  have hsumge : 2 * R.card ≤ ∑ B ∈ R, (B.card - 1) := by
    calc 2 * R.card = ∑ _B ∈ R, 2 := by rw [Finset.sum_const]; simp [mul_comm]
      _ ≤ ∑ B ∈ R, (B.card - 1) := Finset.sum_le_sum hterm
  omega

#print axioms h4PackagedColoringExists_of_colorable_pairDegree_bound
#print axioms exists_pairDegree_colorSum_ge_thirteen_of_colorable_of_not_h4Packaged
#print axioms pairDegree_add_large_excess_eq_twelve
#print axioms largeReplication_le_two_of_pairDegree_ge_eight

#print axioms h4PackagedColoringExists_of_fiveColorable_pairDegree_le_seven
#print axioms exists_pairDegree_ge_eight_of_fiveColorable_of_not_h4Packaged
#print axioms noFiveColoring_or_exists_pairDegree_ge_eight

end LowcliqueColorableMasterSplit
