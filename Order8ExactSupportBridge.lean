import Order8GeometricProfile
import Order8ExactSupportArithmetic

set_option maxRecDepth 1000000
set_option maxHeartbeats 10000000

namespace E19Order8GeometricProfile
open Finset
open E19Order8CoverCounting
open E19Order8CoverProfileGlue
open E19Order8ArithmeticGlue

variable {α : Type*} [DecidableEq α]
variable (B : Fin 8 → Finset α)

def sizeCountEq (n : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin 8 => (B i).card = n).card

theorem sizeCountEq_sum_eq_eight
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    sizeCountEq B 3 + sizeCountEq B 4 + sizeCountEq B 5 = 8 := by
  have hmap : Set.MapsTo (fun i : Fin 8 => (B i).card) (↑(Finset.univ : Finset (Fin 8))) (↑({3,4,5} : Finset Nat)) := by
    intro i hi
    have hs := hsize i
    simp
    omega
  have hcard := Finset.card_eq_sum_card_fiberwise hmap
  simp [sizeCountEq] at hcard ⊢
  omega

#print axioms sizeCountEq_sum_eq_eight


theorem sum_filter_block_card_eq (n : Nat) :
    (∑ i ∈ (Finset.univ : Finset (Fin 8)).filter (fun i : Fin 8 => (B i).card = n), (B i).card) =
      sizeCountEq B n * n := by
  unfold sizeCountEq
  apply Finset.sum_const_nat
  intro i hi
  exact (Finset.mem_filter.mp hi).2

theorem weighted_sizeCountEq_eq_sum_block_cards
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    3 * sizeCountEq B 3 + 4 * sizeCountEq B 4 + 5 * sizeCountEq B 5 =
      ∑ i : Fin 8, (B i).card := by
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 8)),
      (fun i : Fin 8 => (B i).card) i ∈ ({3,4,5} : Finset Nat) := by
    intro i hi
    have hs := hsize i
    simp
    omega
  have hsum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 8)))
    (t := ({3,4,5} : Finset Nat)) (g := fun i : Fin 8 => (B i).card) hmem
    (f := fun i : Fin 8 => (B i).card)
  simp [sizeCountEq, sum_filter_block_card_eq] at hsum ⊢
  omega

#print axioms weighted_sizeCountEq_eq_sum_block_cards

theorem sum_filter_costOf_block_card_eq (n cn : Nat) (hc : costOf n = cn) :
    (∑ i ∈ (Finset.univ : Finset (Fin 8)).filter (fun i : Fin 8 => (B i).card = n),
        costOf (B i).card) =
      sizeCountEq B n * cn := by
  unfold sizeCountEq
  apply Finset.sum_const_nat
  intro i hi
  rw [(Finset.mem_filter.mp hi).2, hc]

theorem weighted_sizeCountEq_cost_eq_sum_block_costs
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5) :
    2 * sizeCountEq B 3 + 5 * sizeCountEq B 4 + 9 * sizeCountEq B 5 =
      ∑ i : Fin 8, costOf (B i).card := by
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 8)),
      (fun i : Fin 8 => (B i).card) i ∈ ({3,4,5} : Finset Nat) := by
    intro i hi
    have hs := hsize i
    simp
    omega
  have hsum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin 8)))
    (t := ({3,4,5} : Finset Nat)) (g := fun i : Fin 8 => (B i).card) hmem
    (f := fun i : Fin 8 => costOf (B i).card)
  have h3 : costOf 3 = 2 := by decide
  have h4 : costOf 4 = 5 := by decide
  have h5 : costOf 5 = 9 := by decide
  simp [sizeCountEq, sum_filter_costOf_block_card_eq, h3, h4, h5] at hsum ⊢
  omega

#print axioms weighted_sizeCountEq_cost_eq_sum_block_costs

/-- Exact-support arithmetic admissibility derived from the actual geometric block-size
distribution.  This replaces the unsound incidence-minimal support shortcut. -/
theorem permitsExactSupportArithmetic_shapeVector_of_geometry
    (linear : ∀ i j : Fin 8, i ≠ j → (B i ∩ B j).card ≤ 1)
    (adj_iff : ∀ i j : Fin 8, i ≠ j → ((B i ∩ B j).Nonempty ↔ adjacent i j = true))
    (hsize : ∀ i : Fin 8, 3 ≤ (B i).card ∧ (B i).card ≤ 5)
    (hpaircost : (∑ i : Fin 8, ((B i).card * ((B i).card - 1) / 2 - 1)) ≤ 23)
    (hsupport : (corePoints B).card = 12 ∨ (corePoints B).card = 13) :
    E19Order8CoverCounting.Aggregate.permitsExactSupportArithmetic
      (shapeVector (pointCliqueCover B)) = true := by
  let n3 := sizeCountEq B 3
  let n4 := sizeCountEq B 4
  let n5 := sizeCountEq B 5
  have hclique : ∀ C ∈ pointCliqueCover B, IsOrder8Clique C := pointCliqueCover_all_clique B adj_iff
  have hsizeF : ∀ C ∈ pointCliqueCover B, 2 ≤ C.card ∧ C.card ≤ 5 := pointCliqueCover_sizes B adj_iff
  have hq := aggregateQ_shapeVector_eq_card (pointCliqueCover B) hclique hsizeF
  have hx := aggregateXA_add_XB_shapeVector_eq_incidence_sum (pointCliqueCover B) hclique hsizeF
  have hcount : n3 + n4 + n5 = 8 := by
    simpa [n3,n4,n5] using sizeCountEq_sum_eq_eight B hsize
  have h3lt : n3 < 9 := by
    have hle : n3 ≤ 8 := by
      change ((Finset.univ : Finset (Fin 8)).filter fun i : Fin 8 => (B i).card = 3).card ≤ 8
      exact (Finset.card_le_univ _).trans_eq (by decide)
    omega
  have h4lt : n4 < 9 := by
    have hle : n4 ≤ 8 := by
      change ((Finset.univ : Finset (Fin 8)).filter fun i : Fin 8 => (B i).card = 4).card ≤ 8
      exact (Finset.card_le_univ _).trans_eq (by decide)
    omega
  have h5lt : n5 < 9 := by
    have hle : n5 ≤ 8 := by
      change ((Finset.univ : Finset (Fin 8)).filter fun i : Fin 8 => (B i).card = 5).card ≤ 8
      exact (Finset.card_le_univ _).trans_eq (by decide)
    omega
  have hcostsum : (∑ i : Fin 8, costOf (B i).card) ≤ 23 := by
    apply le_trans _ hpaircost
    apply Finset.sum_le_sum
    intro i hi
    rw [costOf_eq_pair_cost_of_size (hsize i).1 (hsize i).2]
  have hcostweighted : 2*n3 + 5*n4 + 9*n5 ≤ 23 := by
    have hw := weighted_sizeCountEq_cost_eq_sum_block_costs B hsize
    omega
  have hsizesweighted := weighted_sizeCountEq_eq_sum_block_cards B hsize
  have hsupportrel := corePoints_card_eq_cover_add_sizes_sub_incidence B linear
  have hsupporteq : 3*n3 + 4*n4 + 5*n5 +
      E19Order8CoverCounting.Aggregate.aggregateQ (shapeVector (pointCliqueCover B)) =
        E19Order8CoverCounting.Aggregate.aggregateXA (shapeVector (pointCliqueCover B)) +
          E19Order8CoverCounting.Aggregate.aggregateXB (shapeVector (pointCliqueCover B)) +
          (corePoints B).card := by
    omega
  exact E19Order8CoverCounting.Aggregate.permitsExactSupportArithmetic_eq_true_of_witness
    (shapeVector (pointCliqueCover B)) n3 n4 n5 (corePoints B).card h3lt h4lt h5lt hsupport hcount hsupporteq hcostweighted

#print axioms permitsExactSupportArithmetic_shapeVector_of_geometry



end E19Order8GeometricProfile
