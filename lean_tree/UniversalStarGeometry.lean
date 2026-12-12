import Mathlib

/-!
Universal-star geometry for linear triple systems.

This file proves the finite combinatorial core behind the signed-transversal reduction: in a
linear 3-uniform hypergraph, the petal pairs of distinct star edges through a center are
disjoint.  Under the sharp degree/cardinality equality they cover every non-center vertex.
-/

namespace E19UniversalStarGeometry

open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of a linear hypergraph family through center `x`.  Here a family is represented
directly as a finset of finsets. -/
def starEdges (E : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  E.filter fun e => x ∈ e

/-- Union of the two-point petals obtained by deleting the center from star edges. -/
def petalUnion (E : Finset (Finset V)) (x : V) : Finset V :=
  (starEdges E x).biUnion fun e => e.erase x

theorem erase_petals_disjoint_of_linear
    {E : Finset (Finset V)}
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {x : V} {e f : Finset V}
    (he : e ∈ starEdges E x) (hf : f ∈ starEdges E x) (hne : e ≠ f) :
    Disjoint (e.erase x) (f.erase x) := by
  rw [Finset.disjoint_left]
  intro y hye hyf
  have heE : e ∈ E := (Finset.mem_filter.mp he).1
  have hfE : f ∈ E := (Finset.mem_filter.mp hf).1
  have hxe : x ∈ e := (Finset.mem_filter.mp he).2
  have hxf : x ∈ f := (Finset.mem_filter.mp hf).2
  have hyeE : y ∈ e := (Finset.mem_erase.mp hye).2
  have hyfE : y ∈ f := (Finset.mem_erase.mp hyf).2
  have hyx : y ≠ x := (Finset.mem_erase.mp hye).1
  have hyI : y ∈ e ∩ f := Finset.mem_inter.mpr ⟨hyeE, hyfE⟩
  have hxI : x ∈ e ∩ f := Finset.mem_inter.mpr ⟨hxe, hxf⟩
  have hcap := hlin e heE f hfE hne
  have hsame := Finset.card_le_one.mp hcap y hyI x hxI
  exact hyx hsame

theorem pairwise_petals_disjoint
    {E : Finset (Finset V)}
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (x : V) :
    (↑(starEdges E x) : Set (Finset V)).PairwiseDisjoint fun e => e.erase x := by
  intro e he f hf hne
  exact erase_petals_disjoint_of_linear hlin he hf hne

theorem card_petalUnion
    {E : Finset (Finset V)}
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (h3 : ∀ e ∈ E, e.card = 3)
    (x : V) :
    (petalUnion E x).card = 2 * (starEdges E x).card := by
  rw [petalUnion, Finset.card_biUnion (pairwise_petals_disjoint hlin x)]
  calc
    (∑ e ∈ starEdges E x, (e.erase x).card) = (starEdges E x).card * 2 := by
      apply Finset.sum_const_nat
      intro e he
      have hxe : x ∈ e := (Finset.mem_filter.mp he).2
      have heE : e ∈ E := (Finset.mem_filter.mp he).1
      rw [Finset.card_erase_of_mem hxe, h3 e heE]
    _ = 2 * (starEdges E x).card := Nat.mul_comm _ _

theorem petalUnion_subset_univ_erase
    (E : Finset (Finset V)) (x : V) :
    petalUnion E x ⊆ (Finset.univ : Finset V).erase x := by
  intro y hy
  rw [petalUnion, Finset.mem_biUnion] at hy
  rcases hy with ⟨e, he, hye⟩
  have hyx : y ≠ x := (Finset.mem_erase.mp hye).1
  exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_univ y⟩

/-- Sharp universal-star coverage: if the center degree is `z` on `2z+1` vertices, its petals
cover exactly all non-center vertices. -/
theorem petalUnion_eq_univ_erase_of_sharp
    {E : Finset (Finset V)}
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (h3 : ∀ e ∈ E, e.card = 3)
    (x : V) {z : ℕ}
    (hz : (starEdges E x).card = z)
    (hn : Fintype.card V = 2*z + 1) :
    petalUnion E x = (Finset.univ : Finset V).erase x := by
  apply Finset.eq_of_subset_of_card_le (petalUnion_subset_univ_erase E x)
  rw [card_petalUnion hlin h3 x, hz]
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hn]
  omega


/-- Outside vertices not covered by any petal of the maximum star. -/
def uncoveredPetals (E : Finset (Finset V)) (x : V) : Finset V :=
  ((Finset.univ : Finset V).erase x) \ petalUnion E x

/-- Quantitative near-universal-star slack: the number of uncovered outside vertices is
`n−1−2z`, independently of any structural assumption beyond linear triple edges. -/
theorem card_uncoveredPetals
    {E : Finset (Finset V)}
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    (h3 : ∀ e ∈ E, e.card = 3)
    (x : V) {z n : ℕ}
    (hz : (starEdges E x).card = z)
    (hn : Fintype.card V = n) :
    (uncoveredPetals E x).card = n - 1 - 2*z := by
  rw [uncoveredPetals, Finset.card_sdiff]
  have hinter : petalUnion E x ∩ (Finset.univ : Finset V).erase x = petalUnion E x := by
    rw [Finset.inter_eq_left]
    exact petalUnion_subset_univ_erase E x
  rw [hinter]
  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hn]
  rw [card_petalUnion hlin h3 x, hz]

/-- Linearity forces every non-center triple to use at most one endpoint from each star petal. -/
theorem not_two_mem_same_petal_of_linear
    {E : Finset (Finset V)}
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {x : V} {T e : Finset V}
    (hTE : T ∈ E) (he : e ∈ starEdges E x) (hxT : x ∉ T)
    {u v : V} (hne : u ≠ v)
    (huT : u ∈ T) (hvT : v ∈ T)
    (huP : u ∈ e.erase x) (hvP : v ∈ e.erase x) :
    False := by
  have heE : e ∈ E := (Finset.mem_filter.mp he).1
  have hxe : x ∈ e := (Finset.mem_filter.mp he).2
  have hTe : T ≠ e := by
    intro h
    exact hxT (h ▸ hxe)
  have huE : u ∈ e := (Finset.mem_erase.mp huP).2
  have hvE : v ∈ e := (Finset.mem_erase.mp hvP).2
  have huI : u ∈ T ∩ e := Finset.mem_inter.mpr ⟨huT, huE⟩
  have hvI : v ∈ T ∩ e := Finset.mem_inter.mpr ⟨hvT, hvE⟩
  have hcap := hlin T hTE e heE hTe
  exact hne (Finset.card_le_one.mp hcap u huI v hvI)

/-- Non-center edges: in the universal-star decomposition these are the transversal blocks. -/
def noncenterEdges (E : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  E.filter fun T => x ∉ T

/-- Two non-center vertices belong to the same star petal. -/
def samePetal (E : Finset (Finset V)) (x u v : V) : Prop :=
  ∃ e ∈ starEdges E x, u ∈ e.erase x ∧ v ∈ e.erase x

/-- Same-petal pairs are never covered by a non-center transversal edge. -/
theorem no_noncenter_edge_of_same_petal
    {E : Finset (Finset V)}
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (e ∩ f).card ≤ 1)
    {x u v : V} (hne : u ≠ v)
    (hsame : samePetal E x u v)
    {T : Finset V} (hT : T ∈ noncenterEdges E x) :
    ¬ (u ∈ T ∧ v ∈ T) := by
  rintro ⟨huT, hvT⟩
  rcases hsame with ⟨e, he, huP, hvP⟩
  exact not_two_mem_same_petal_of_linear hlin
    (Finset.mem_filter.mp hT).1 he (Finset.mem_filter.mp hT).2 hne huT hvT huP hvP

/-- Cross-petal GDD coverage: if every ambient pair is covered uniquely, then every pair from
distinct star petals is covered uniquely by a non-center transversal edge.  This is the exact
pair-existence part of the type-`2^z` 3-GDD reformulation. -/
theorem cross_petal_pair_unique
    {E : Finset (Finset V)}
    (hcov : ∀ u v : V, u ≠ v → ∃! T : Finset V, T ∈ E ∧ u ∈ T ∧ v ∈ T)
    (x u v : V) (huv : u ≠ v) (hux : u ≠ x) (hvx : v ≠ x)
    (hdiff : ¬ samePetal E x u v) :
    ∃! T : Finset V, T ∈ noncenterEdges E x ∧ u ∈ T ∧ v ∈ T := by
  obtain ⟨T0, hT0, huniq⟩ := hcov u v huv
  have hxT0 : x ∉ T0 := by
    intro hx
    apply hdiff
    refine ⟨T0, ?_, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hT0.1, hx⟩
    · exact Finset.mem_erase.mpr ⟨hux, hT0.2.1⟩
    · exact Finset.mem_erase.mpr ⟨hvx, hT0.2.2⟩
  refine ⟨T0, ?_, ?_⟩
  · exact ⟨Finset.mem_filter.mpr ⟨hT0.1, hxT0⟩, hT0.2⟩
  · intro T hT
    apply huniq T
    exact ⟨(Finset.mem_filter.mp hT.1).1, hT.2⟩

end E19UniversalStarGeometry
