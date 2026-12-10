import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace E19UniversalStar

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def deg (F : Finset (Finset α)) (x : α) : Nat :=
  (F.filter fun B => x ∈ B).card

def starBlocks (F : Finset (Finset α)) (x : α) : Finset (Finset α) :=
  F.filter fun B => x ∈ B

def petal (B : Finset α) (x : α) : Finset α := B.erase x

def petalUnion (F : Finset (Finset α)) (x : α) : Finset α :=
  (starBlocks F x).biUnion fun B => petal B x

lemma mem_starBlocks {F : Finset (Finset α)} {x : α} {B : Finset α} :
    B ∈ starBlocks F x ↔ B ∈ F ∧ x ∈ B := by
  simp [starBlocks]

lemma petal_card_two {F : Finset (Finset α)} {x : α} {B : Finset α}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (hB : B ∈ starBlocks F x) :
    (petal B x).card = 2 := by
  have hBF : B ∈ F := (mem_starBlocks.mp hB).1
  have hxB : x ∈ B := (mem_starBlocks.mp hB).2
  unfold petal
  rw [Finset.card_erase_of_mem hxB, rank3 B hBF]

lemma disjoint_petals_of_linear {F : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    {x : α} {B C : Finset α}
    (hB : B ∈ starBlocks F x) (hC : C ∈ starBlocks F x) (hne : B ≠ C) :
    Disjoint (petal B x) (petal C x) := by
  rw [Finset.disjoint_left]
  intro y hyB hyC
  have hyne : y ≠ x := by
    intro h
    exact (Finset.mem_erase.mp hyB).1 (h ▸ rfl)
  have hBF : B ∈ F := (mem_starBlocks.mp hB).1
  have hCF : C ∈ F := (mem_starBlocks.mp hC).1
  have hxB : x ∈ B := (mem_starBlocks.mp hB).2
  have hxC : x ∈ C := (mem_starBlocks.mp hC).2
  have hyI : y ∈ B ∩ C := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hyB).2, (Finset.mem_erase.mp hyC).2⟩
  have hxI : x ∈ B ∩ C := Finset.mem_inter.mpr ⟨hxB, hxC⟩
  have hcard := linear B hBF C hCF hne
  exact hyne (Finset.card_le_one.mp hcard y hyI x hxI)

lemma petalUnion_card {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (x : α) :
    (petalUnion F x).card = 2 * deg F x := by
  classical
  unfold petalUnion deg starBlocks
  rw [Finset.card_biUnion]
  · calc ∑ B ∈ F.filter (fun B => x ∈ B), (petal B x).card
        = ∑ B ∈ F.filter (fun B => x ∈ B), 2 := by
          refine Finset.sum_congr rfl fun B hB => ?_
          exact petal_card_two rank3 (by simpa [starBlocks] using hB)
      _ = 2 * (F.filter fun B => x ∈ B).card := by
          rw [Finset.sum_const]
          rw [Nat.nsmul_eq_mul, Nat.mul_comm]
  · intro B hB C hC hne
    rw [Function.onFun]
    exact disjoint_petals_of_linear linear (by simpa [starBlocks] using hB)
      (by simpa [starBlocks] using hC) hne

lemma petalUnion_subset_erase {V : Finset α} {F : Finset (Finset α)} {x : α}
    (blocks_subset : ∀ B ∈ F, B ⊆ V) :
    petalUnion F x ⊆ V.erase x := by
  intro y hy
  simp only [petalUnion, Finset.mem_biUnion, petal] at hy
  obtain ⟨B,hB,hyB⟩ := hy
  have hBF : B ∈ F := (mem_starBlocks.mp hB).1
  have hyne : y ≠ x := (Finset.mem_erase.mp hyB).1
  have hyBfull : y ∈ B := (Finset.mem_erase.mp hyB).2
  exact Finset.mem_erase.mpr ⟨hyne, blocks_subset B hBF hyBfull⟩

/-- Zero-slack universal-star decomposition.  If the petals around `x` already account for
all `V.card-1` outside vertices, then they exactly partition `V.erase x`. -/
theorem petalUnion_eq_erase_of_zero_slack {V : Finset α} {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (blocks_subset : ∀ B ∈ F, B ⊆ V)
    (hxV : x ∈ V)
    (hfill : V.card = 2 * deg F x + 1) :
    petalUnion F x = V.erase x := by
  classical
  apply Finset.eq_of_subset_of_card_le (petalUnion_subset_erase blocks_subset)
  have houtcard : (V.erase x).card = 2 * deg F x := by
    rw [Finset.card_erase_of_mem hxV, hfill]
    omega
  rw [houtcard, petalUnion_card rank3 linear x]

/-- Membership form of the zero-slack universal-star decomposition. -/
theorem exists_star_petal_of_mem_erase {V : Finset α} {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (blocks_subset : ∀ B ∈ F, B ⊆ V)
    (hxV : x ∈ V)
    (hfill : V.card = 2 * deg F x + 1)
    {y : α} (hy : y ∈ V.erase x) :
    ∃ B ∈ starBlocks F x, y ∈ petal B x := by
  have hu := petalUnion_eq_erase_of_zero_slack rank3 linear blocks_subset hxV hfill
  have hyU : y ∈ petalUnion F x := by rwa [hu]
  simpa [petalUnion] using hyU

/-- Uniqueness form: an outside vertex lies in at most one star petal. -/
theorem petal_unique_of_linear {F : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    {x y : α} {B C : Finset α}
    (hB : B ∈ starBlocks F x) (hC : C ∈ starBlocks F x)
    (hyB : y ∈ petal B x) (hyC : y ∈ petal C x) :
    B = C := by
  by_contra hne
  have hd := disjoint_petals_of_linear linear hB hC hne
  exact (Finset.disjoint_left.mp hd hyB) hyC

/-- Signed-transversal interface for a block avoiding the center: it uses at most one endpoint
from each star petal. -/
theorem transversal_at_most_one_per_petal {F : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    {x : α} {E B : Finset α}
    (hE : E ∈ F) (hxE : x ∉ E)
    (hB : B ∈ starBlocks F x) :
    (E ∩ petal B x).card ≤ 1 := by
  have hBF : B ∈ F := (mem_starBlocks.mp hB).1
  have hxB : x ∈ B := (mem_starBlocks.mp hB).2
  have hne : E ≠ B := by
    intro h
    exact hxE (h ▸ hxB)
  have hcap := linear E hE B hBF hne
  have hsub : E ∩ petal B x ⊆ E ∩ B := by
    intro y hy
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
      (Finset.mem_erase.mp (Finset.mem_inter.mp hy).2).2⟩
  exact (Finset.card_le_card hsub).trans hcap

#print axioms petalUnion_eq_erase_of_zero_slack
#print axioms exists_star_petal_of_mem_erase
#print axioms transversal_at_most_one_per_petal

/-- Exact unique-petal form of the universal-star decomposition. -/
theorem exists_unique_star_petal_of_mem_erase {V : Finset α} {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (blocks_subset : ∀ B ∈ F, B ⊆ V)
    (hxV : x ∈ V)
    (hfill : V.card = 2 * deg F x + 1)
    {y : α} (hy : y ∈ V.erase x) :
    ∃! B, B ∈ starBlocks F x ∧ y ∈ petal B x := by
  obtain ⟨B,hB,hyB⟩ := exists_star_petal_of_mem_erase rank3 linear blocks_subset hxV hfill hy
  refine ⟨B, ⟨hB, hyB⟩, ?_⟩
  intro C hC
  exact petal_unique_of_linear linear hC.1 hB hC.2 hyB

/-- Every vertex of a center-avoiding block lies in a unique star petal. -/
theorem exists_unique_star_petal_of_block_vertex {V : Finset α} {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (blocks_subset : ∀ B ∈ F, B ⊆ V)
    (hxV : x ∈ V)
    (hfill : V.card = 2 * deg F x + 1)
    {E : Finset α} (hE : E ∈ F) (hxE : x ∉ E)
    {y : α} (hyE : y ∈ E) :
    ∃! B, B ∈ starBlocks F x ∧ y ∈ petal B x := by
  have hyne : y ≠ x := by
    intro h
    exact hxE (h ▸ hyE)
  have hyV : y ∈ V := blocks_subset E hE hyE
  exact exists_unique_star_petal_of_mem_erase rank3 linear blocks_subset hxV hfill
    (Finset.mem_erase.mpr ⟨hyne, hyV⟩)

/-- Distinct vertices of a center-avoiding block cannot lie in the same petal. -/
theorem distinct_petals_of_distinct_vertices {F : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    {x y z : α} {E B C : Finset α}
    (hE : E ∈ F) (hxE : x ∉ E)
    (hyE : y ∈ E) (hzE : z ∈ E) (hyz : y ≠ z)
    (hB : B ∈ starBlocks F x) (hC : C ∈ starBlocks F x)
    (hyB : y ∈ petal B x) (hzC : z ∈ petal C x) :
    B ≠ C := by
  intro hBC
  subst C
  have hyI : y ∈ E ∩ petal B x := Finset.mem_inter.mpr ⟨hyE, hyB⟩
  have hzI : z ∈ E ∩ petal B x := Finset.mem_inter.mpr ⟨hzE, hzC⟩
  have hle := transversal_at_most_one_per_petal linear hE hxE hB
  have hlt : 1 < (E ∩ petal B x).card :=
    Finset.one_lt_card.mpr ⟨y, hyI, z, hzI, hyz⟩
  exact (not_lt_of_ge hle) hlt

/-- Exact signed-transversal form: a center-avoiding triple meets three pairwise distinct
zero-slack star petals, one endpoint in each. -/
theorem exists_three_distinct_petals_of_centerless_triple {V : Finset α} {F : Finset (Finset α)}
    (rank3 : ∀ E ∈ F, E.card = 3)
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (blocks_subset : ∀ B ∈ F, B ⊆ V)
    (hxV : x ∈ V)
    (hfill : V.card = 2 * deg F x + 1)
    {E : Finset α} (hE : E ∈ F) (hxE : x ∉ E) :
    ∃ y z w B C D,
      y ≠ z ∧ y ≠ w ∧ z ≠ w ∧ E = {y, z, w} ∧
      B ∈ starBlocks F x ∧ C ∈ starBlocks F x ∧ D ∈ starBlocks F x ∧
      y ∈ petal B x ∧ z ∈ petal C x ∧ w ∈ petal D x ∧
      B ≠ C ∧ B ≠ D ∧ C ≠ D := by
  obtain ⟨y,z,w,hyz,hyw,hzw,hEeq⟩ := Finset.card_eq_three.mp (rank3 E hE)
  have hyE : y ∈ E := by simp [hEeq]
  have hzE : z ∈ E := by simp [hEeq]
  have hwE : w ∈ E := by simp [hEeq]
  obtain ⟨B,hBy,hBu⟩ := exists_unique_star_petal_of_block_vertex
    rank3 linear blocks_subset hxV hfill hE hxE hyE
  obtain ⟨C,hCz,hCu⟩ := exists_unique_star_petal_of_block_vertex
    rank3 linear blocks_subset hxV hfill hE hxE hzE
  obtain ⟨D,hDw,hDu⟩ := exists_unique_star_petal_of_block_vertex
    rank3 linear blocks_subset hxV hfill hE hxE hwE
  refine ⟨y,z,w,B,C,D,hyz,hyw,hzw,hEeq,
    hBy.1,hCz.1,hDw.1,hBy.2,hCz.2,hDw.2,?_,?_,?_⟩
  · exact distinct_petals_of_distinct_vertices linear hE hxE hyE hzE hyz
      hBy.1 hCz.1 hBy.2 hCz.2
  · exact distinct_petals_of_distinct_vertices linear hE hxE hyE hwE hyw
      hBy.1 hDw.1 hBy.2 hDw.2
  · exact distinct_petals_of_distinct_vertices linear hE hxE hzE hwE hzw
      hCz.1 hDw.1 hCz.2 hDw.2

#print axioms distinct_petals_of_distinct_vertices
#print axioms exists_three_distinct_petals_of_centerless_triple

#print axioms exists_unique_star_petal_of_mem_erase
#print axioms exists_unique_star_petal_of_block_vertex


end E19UniversalStar
