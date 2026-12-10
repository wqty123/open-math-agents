import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Kernel-friendly prototype for the exact slack decomposition behind the uniform
one-move star bound.  This is independent of the large reduction artifact and is
intended as a reusable semantic interface lemma.
-/

namespace E19SlackProto

open Finset
open scoped Classical

variable {n : ℕ}

/-- Number of blocks of `K` incident with `v`. -/
def deg (K : Finset (Finset (Fin n))) (v : Fin n) : ℕ :=
  (K.filter fun B => v ∈ B).card

/-- Sum of vertex degrees around a block. -/
def degSum (K : Finset (Finset (Fin n))) (B : Finset (Fin n)) : ℕ :=
  ∑ v ∈ B, deg K v

/-- Sum of degrees in `K.erase T` around `T`. -/
def eraseDegSum (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) : ℕ :=
  ∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card

/-- The star of blocks incident with `x`. -/
def star (K : Finset (Finset (Fin n))) (x : Fin n) : Finset (Finset (Fin n)) :=
  K.filter fun B => x ∈ B

/-- Petals of the star at `x`: all other vertices occurring in star blocks. -/
def petals (K : Finset (Finset (Fin n))) (x : Fin n) : Finset (Fin n) :=
  (star K x).biUnion fun B => B.erase x

/-- Vertices neither equal to `x` nor lying in any petal of its star. -/
def outsideStar (K : Finset (Finset (Fin n))) (x : Fin n) : Finset (Fin n) :=
  (univ.erase x) \ petals K x

/-- Double counting `∑ v, deg_K(v) = ∑ A ∈ K, A.card`. -/
lemma sum_deg_eq_sum_card (K : Finset (Finset (Fin n))) :
    ∑ v : Fin n, deg K v = ∑ A ∈ K, A.card := by
  calc ∑ v : Fin n, deg K v
      = ∑ v : Fin n, ∑ A ∈ K, if v ∈ A then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          dsimp [deg]
          rw [card_filter]
    _ = ∑ A ∈ K, ∑ v : Fin n, if v ∈ A then 1 else 0 := sum_comm
    _ = ∑ A ∈ K, A.card := by
          refine sum_congr rfl fun A _ => ?_
          rw [← card_filter]
          congr 1
          ext v
          simp

/-- If `K` is `r`-uniform, its total degree is `r * |K|`. -/
lemma total_degree_eq {r : ℕ} (K : Finset (Finset (Fin n)))
    (unif : ∀ A ∈ K, A.card = r) :
    ∑ v : Fin n, deg K v = r * K.card := by
  rw [sum_deg_eq_sum_card]
  calc ∑ A ∈ K, A.card = ∑ _A ∈ K, r := sum_congr rfl unif
    _ = r * K.card := by
      rw [sum_const]
      change #K * r = r * #K
      rw [Nat.mul_comm]

/-- The erase-degree sum around `T` differs from the ordinary degree sum by `|T|`. -/
lemma eraseDegSum_add_card (K : Finset (Finset (Fin n))) (T : Finset (Fin n))
    (hTK : T ∈ K) :
    eraseDegSum K T + T.card = degSum K T := by
  have hpt : ∀ v ∈ T, ((K.erase T).filter (fun B => v ∈ B)).card + 1 =
      (K.filter (fun B => v ∈ B)).card := by
    intro v hvT
    have heq : (K.erase T).filter (fun B => v ∈ B) =
        (K.filter (fun B => v ∈ B)).erase T := by
      ext B
      simp only [mem_filter, mem_erase]
      tauto
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hTK, hvT⟩)]
    have hpos : 0 < (K.filter (fun B => v ∈ B)).card :=
      card_pos.mpr ⟨T, mem_filter.mpr ⟨hTK, hvT⟩⟩
    omega
  calc eraseDegSum K T + T.card
      = (∑ v ∈ T, ((K.erase T).filter fun B => v ∈ B).card) + ∑ _v ∈ T, 1 := by
        dsimp [eraseDegSum]
        rw [sum_const]
        simp
    _ = ∑ v ∈ T, (((K.erase T).filter fun B => v ∈ B).card + 1) :=
        (sum_add_distrib).symm
    _ = degSum K T := sum_congr rfl hpt

/-- In a linear hypergraph, distinct petals of a star are disjoint. -/
lemma star_petals_pairwise (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) (x : Fin n) :
    ((star K x : Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
      (fun B => B.erase x) := by
  intro B₁ hB₁ B₂ hB₂ hne
  refine disjoint_left.mpr fun w hw1 hw2 => ?_
  have hwx : w ≠ x := (mem_erase.mp hw1).1
  have hsub : ({x, w} : Finset (Fin n)) ⊆ B₁ ∩ B₂ :=
    insert_subset (mem_inter.mpr ⟨(mem_filter.mp hB₁).2, (mem_filter.mp hB₂).2⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hw1).2, (mem_erase.mp hw2).2⟩))
  have hle := (card_le_card hsub).trans
    (linear B₁ (mem_filter.mp hB₁).1 B₂ (mem_filter.mp hB₂).1 hne)
  rw [card_pair hwx.symm] at hle
  omega

/-- Exact degree-sum expansion over a star. -/
lemma star_degSum_expand (K : Finset (Finset (Fin n)))
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1) (x : Fin n) :
    ∑ B ∈ star K x, degSum K B =
      (star K x).card * deg K x +
        ∑ y ∈ petals K x, deg K y := by
  have hpw := star_petals_pairwise K linear x
  have hpt : ∀ B ∈ star K x, degSum K B =
      deg K x + ∑ y ∈ B.erase x, deg K y := by
    intro B hB
    exact (add_sum_erase B (fun y => deg K y) (mem_filter.mp hB).2).symm
  calc ∑ B ∈ star K x, degSum K B
      = ∑ B ∈ star K x, (deg K x + ∑ y ∈ B.erase x, deg K y) :=
        sum_congr rfl hpt
    _ = (∑ _B ∈ star K x, deg K x) +
          ∑ B ∈ star K x, ∑ y ∈ B.erase x, deg K y := sum_add_distrib
    _ = (star K x).card * deg K x + ∑ y ∈ petals K x, deg K y := by
        rw [sum_const, ← sum_biUnion hpw]
        rfl

/-- Petals lie in `univ.erase x`. -/
lemma petals_subset_erase (K : Finset (Finset (Fin n))) (x : Fin n) :
    petals K x ⊆ univ.erase x := by
  intro w hw
  obtain ⟨B, -, hwB⟩ := mem_biUnion.mp hw
  exact mem_erase.mpr ⟨(mem_erase.mp hwB).1, mem_univ w⟩

/-- Total degree partitioned into the center, outside vertices, and petals. -/
lemma total_degree_partition (K : Finset (Finset (Fin n))) (x : Fin n) :
    deg K x + (∑ y ∈ outsideStar K x, deg K y) + (∑ y ∈ petals K x, deg K y) =
      ∑ y : Fin n, deg K y := by
  have hp := petals_subset_erase K x
  have hp_er : ∑ y ∈ outsideStar K x, deg K y + ∑ y ∈ petals K x, deg K y =
      ∑ y ∈ univ.erase x, deg K y := by
    dsimp [outsideStar]
    exact sum_sdiff hp
  calc deg K x + (∑ y ∈ outsideStar K x, deg K y) + (∑ y ∈ petals K x, deg K y)
      = deg K x + ((∑ y ∈ outsideStar K x, deg K y) + (∑ y ∈ petals K x, deg K y)) := by
        rw [add_assoc]
    _ = deg K x + ∑ y ∈ univ.erase x, deg K y := by rw [hp_er]
    _ = ∑ y : Fin n, deg K y := add_sum_erase univ (fun y => deg K y) (mem_univ x)

/-- Degree-sum defect decomposition over the star of `x`, assuming `T` minimizes degree sum. -/
lemma star_degSum_min_defect (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n)
    (hTmin : ∀ B ∈ K, degSum K T ≤ degSum K B) :
    ∑ B ∈ star K x, degSum K B =
      (star K x).card * degSum K T +
        ∑ B ∈ star K x, (degSum K B - degSum K T) := by
  have hpt : ∀ B ∈ star K x, degSum K T + (degSum K B - degSum K T) = degSum K B := by
    intro B hB
    exact Nat.add_sub_of_le (hTmin B (mem_filter.mp hB).1)
  calc ∑ B ∈ star K x, degSum K B
      = ∑ B ∈ star K x, (degSum K T + (degSum K B - degSum K T)) :=
        (sum_congr rfl hpt).symm
    _ = (∑ _B ∈ star K x, degSum K T) +
          ∑ B ∈ star K x, (degSum K B - degSum K T) := sum_add_distrib
    _ = (star K x).card * degSum K T +
          ∑ B ∈ star K x, (degSum K B - degSum K T) := by
        rw [sum_const]
        rfl

/-- **Exact slack decomposition for the uniform one-move star inequality**.

Let `z` be the degree of `x`, `D` the erase-degree sum around a minimum-degree-sum
block `T`, and suppose `T.card = r`.  Then the slack in the W9 inequality
`z * (D+r+1) ≤ z²+r|K|` is exactly the sum of
1. degree-sum excesses of star blocks over `T`, and
2. total degree mass outside the center and petals of the star.

The statement is addition-only, so it is suitable for kernel checking without
integer subtraction side conditions. -/
theorem one_move_slack_decomposition {r : ℕ}
    (K : Finset (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n)
    (hTK : T ∈ K) (hTr : T.card = r)
    (unif : ∀ A ∈ K, A.card = r)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (hTmin : ∀ B ∈ K, degSum K T ≤ degSum K B) :
    (star K x).card * (eraseDegSum K T + r + 1) +
        (∑ B ∈ star K x, (degSum K B - degSum K T)) +
        (∑ y ∈ outsideStar K x, deg K y)
      = (star K x).card * (star K x).card + r * K.card := by
  let z := (star K x).card
  have hzdeg : deg K x = z := rfl
  have hD : eraseDegSum K T + r = degSum K T := by
    have h := eraseDegSum_add_card K T hTK
    rwa [hTr] at h
  have hstar := star_degSum_expand K linear x
  have hdiff := star_degSum_min_defect K T x hTmin
  have hpart := total_degree_partition K x
  have htot := total_degree_eq K unif
  have hzcard : z * deg K x = z * z := by rw [hzdeg]
  -- All following combinations are linear equalities in the already-computed finite sums.
  have hD1 : z * (eraseDegSum K T + r + 1) = z * degSum K T + z := by
    have hz : eraseDegSum K T + r + 1 = degSum K T + 1 := by omega
    rw [hz, mul_add, mul_one]
  have hpart' : z + (∑ y ∈ outsideStar K x, deg K y) + (∑ y ∈ petals K x, deg K y) =
      r * K.card := by
    rw [← htot, ← hpart]
    rw [hzdeg]
  -- Rewrite the star expansion and defect equations in terms of `z`.
  have hstar' : ∑ B ∈ star K x, degSum K B =
      z * z + ∑ y ∈ petals K x, deg K y := by
    simpa [z, hzdeg] using hstar
  have hdiff' : ∑ B ∈ star K x, degSum K B =
      z * degSum K T + ∑ B ∈ star K x, (degSum K B - degSum K T) := by
    simpa [z] using hdiff
  change z * (eraseDegSum K T + r + 1) +
      (∑ B ∈ star K x, (degSum K B - degSum K T)) +
      (∑ y ∈ outsideStar K x, deg K y)
    = z * z + r * K.card
  linarith only [hD1, hstar', hdiff', hpart']

end E19SlackProto
