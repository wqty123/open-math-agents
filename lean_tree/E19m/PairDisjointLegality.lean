import Mathlib

/-!
Exact semantic equivalence between the anchored bitstream's covered-pair disjointness test
and blockwise linearity `(B ∩ U).card ≤ 1`.
-/

namespace E19PairDisjointLegality

open Finset

/-- The unordered vertex pairs already covered by a family of blocks. -/
def coveredPairs (W : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  W.biUnion fun U => U.powersetCard 2

/-- Bitstream `used.isdisjoint(pairmask(B))` is exactly blockwise linearity.  Here
`pairmask(B)` is semantically `B.powersetCard 2` and `used` is `coveredPairs W`. -/
theorem disjoint_coveredPairs_iff_linear
    (W : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) :
    Disjoint (B.powersetCard 2) (coveredPairs W) ↔
      ∀ U ∈ W, (B ∩ U).card ≤ 1 := by
  constructor
  · intro hd U hU
    by_contra hnot
    have hgt : 1 < (B ∩ U).card := Nat.lt_of_not_ge hnot
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    let P : Finset (Fin 13) := {x,y}
    have hcardP : P.card = 2 := by simp [P, hxy]
    have hPB : P ∈ B.powersetCard 2 := by
      rw [Finset.mem_powersetCard]
      constructor
      · intro z hz
        simp [P] at hz
        rcases hz with rfl | rfl
        · exact (Finset.mem_inter.mp hx).1
        · exact (Finset.mem_inter.mp hy).1
      · exact hcardP
    have hPW : P ∈ coveredPairs W := by
      rw [coveredPairs, Finset.mem_biUnion]
      refine ⟨U,hU,?_⟩
      rw [Finset.mem_powersetCard]
      constructor
      · intro z hz
        simp [P] at hz
        rcases hz with rfl | rfl
        · exact (Finset.mem_inter.mp hx).2
        · exact (Finset.mem_inter.mp hy).2
      · exact hcardP
    have hempty : B.powersetCard 2 ∩ coveredPairs W = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp hd
    have hmem : P ∈ B.powersetCard 2 ∩ coveredPairs W := Finset.mem_inter.mpr ⟨hPB,hPW⟩
    rw [hempty] at hmem
    simp at hmem
  · intro hlin
    rw [Finset.disjoint_left]
    intro P hPB hPW
    rw [Finset.mem_powersetCard] at hPB
    rw [coveredPairs, Finset.mem_biUnion] at hPW
    obtain ⟨U,hU,hPU⟩ := hPW
    rw [Finset.mem_powersetCard] at hPU
    have hsub : P ⊆ B ∩ U := by
      intro z hz
      exact Finset.mem_inter.mpr ⟨hPB.1 hz,hPU.1 hz⟩
    have h2le : 2 ≤ (B ∩ U).card := by
      rw [← hPB.2]
      exact Finset.card_le_card hsub
    have h1 := hlin U hU
    omega

#print axioms disjoint_coveredPairs_iff_linear

end E19PairDisjointLegality
