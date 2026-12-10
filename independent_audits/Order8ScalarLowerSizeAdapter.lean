import Order8ScalarLowcliqueCaseSplit
import Order8LargeBlockCost

/-!
# Lower-size-only adapter for order-8 indexed-core obstruction

Natural large-block extraction gives `3 ≤ |B|` for every ambient large block.  The upper
bound `|B| ≤ 5` is not an extra geometric assumption: with at least eight ambient blocks and
actual pair-cost budget at most 23, a size-six block would already force cost at least
`14 + 7·2 = 28`.
-/

namespace Order8ScalarLowerSizeAdapter

open E19Order8LargeBlockCost Order8ScalarLowcliqueCaseSplit Order8BitDFS E19Order8CoverCounting

/-- General ambient version of the pair-cost size cap. -/
theorem ambient_block_card_le_five_of_cost23
    {α : Type*} [DecidableEq α] {m : Nat} (hm8 : 8 ≤ m)
    (A : Fin m → Finset α)
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, actualPairCost ((A j).card)) ≤ 23)
    (k : Fin m) : (A k).card ≤ 5 := by
  by_contra hnot
  have h6 : 6 ≤ (A k).card := by omega
  have hkcost : 14 ≤ actualPairCost ((A k).card) :=
    fourteen_le_actualPairCost_of_six_le h6
  have herase_le : (∑ i ∈ (Finset.univ : Finset (Fin m)).erase k, 2) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin m)).erase k, actualPairCost ((A i).card) := by
    apply Finset.sum_le_sum
    intro i hi
    exact two_le_actualPairCost_of_three_le (hlarge i)
  have herase_card : ((Finset.univ : Finset (Fin m)).erase k).card = m - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp
  have hconst : (∑ i ∈ (Finset.univ : Finset (Fin m)).erase k, 2) = 2 * (m - 1) := by
    rw [Finset.sum_const, herase_card, smul_eq_mul, mul_comm]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
    (fun i => actualPairCost ((A i).card)) (Finset.mem_univ k)
  omega

#print axioms ambient_block_card_le_five_of_cost23

/-- Natural lower-size form of the final relabelled indexed-core obstruction.  The upper block
size needed by the scalar chain is derived here from injectivity (`8 ≤ m`) and the actual
pair-cost budget. -/
theorem no_embedded_geometry_order8_of_relabelled_alignment_lower
    {α : Type*} [DecidableEq α] {m : Nat}
    (A : Fin m → Finset α) (embed : Fin 8 → Fin m)
    (hinj : Function.Injective embed)
    (linear : ∀ i j : Fin 8, i ≠ j → ((A (embed i)) ∩ (A (embed j))).card ≤ 1)
    (halign : ∃ σ : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, i ≠ j →
      (((A (embed i)) ∩ (A (embed j))).Nonempty ↔ adjacent (σ i) (σ j) = true))
    (hlarge : ∀ j : Fin m, 3 ≤ (A j).card)
    (hbudget : (∑ j : Fin m, ((A j).card * ((A j).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (ambientPoints A).card = 12 ∨ (ambientPoints A).card = 13) :
    False := by
  have hm8 : 8 ≤ m := by
    have hle : Fintype.card (Fin 8) ≤ Fintype.card (Fin m) :=
      Fintype.card_le_of_injective embed hinj
    simp at hle
    exact hle
  have hsize : ∀ j : Fin m, 3 ≤ (A j).card ∧ (A j).card ≤ 5 := by
    intro j
    exact ⟨hlarge j,
      ambient_block_card_le_five_of_cost23 hm8 A hlarge hbudget j⟩
  exact no_embedded_geometry_order8_of_relabelled_alignment_full
    A embed hinj linear halign hsize hbudget hsupport

#print axioms no_embedded_geometry_order8_of_relabelled_alignment_lower

end Order8ScalarLowerSizeAdapter
