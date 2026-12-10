import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Clique

namespace E19LinearPointClique

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

/-- Core blocks incident with a point. This is the clique that the point induces in the
core intersection graph. -/
def pointClique (C : Finset (Finset α)) (p : α) : Finset (Finset α) :=
  C.filter fun B => p ∈ B

/-- The intersection/line graph of a core family: vertices are core blocks, adjacent iff the
distinct blocks intersect. -/
def blockIntersectionGraph (C : Finset (Finset α)) : SimpleGraph C where
  Adj A B := A ≠ B ∧ (A.1 ∩ B.1).Nonempty
  symm := ⟨fun A B h => ⟨h.1.symm, by simpa [Finset.inter_comm] using h.2⟩⟩
  loopless := ⟨fun A h => h.1 rfl⟩

/-- The point-clique represented as vertices of `blockIntersectionGraph`. -/
def pointCliqueVertices (C : Finset (Finset α)) (p : α) : Finset C :=
  Finset.univ.filter fun B => p ∈ B.1

/-- Every point-clique is literally a clique of the core intersection graph. -/
theorem isClique_pointCliqueVertices (C : Finset (Finset α)) (p : α) :
    (blockIntersectionGraph C).IsClique ↑(pointCliqueVertices C p) := by
  intro A hA B hB hne
  change A ∈ pointCliqueVertices C p at hA
  change B ∈ pointCliqueVertices C p at hB
  simp [pointCliqueVertices] at hA hB
  refine ⟨hne,⟨p,?_⟩⟩
  exact Finset.mem_inter.mpr ⟨hA,hB⟩

#print axioms isClique_pointCliqueVertices

/-- Non-private/shared points of a core block: points lying in at least two core blocks. -/
def sharedPointsInBlock (C : Finset (Finset α)) (B : Finset α) : Finset α :=
  B.filter fun p => 2 ≤ (pointClique C p).card

/-- Private points of a core block: points lying in no other core block. -/
def privatePointsInBlock (C : Finset (Finset α)) (B : Finset α) : Finset α :=
  B.filter fun p => (pointClique C p).card = 1

/-- Distinct point-cliques incident with the core block `B`. -/
def incidenceCliques (C : Finset (Finset α)) (B : Finset α) : Finset (Finset (Finset α)) :=
  (sharedPointsInBlock C B).image (pointClique C)

lemma mem_pointClique {C : Finset (Finset α)} {p : α} {B : Finset α} :
    B ∈ pointClique C p ↔ B ∈ C ∧ p ∈ B := by
  simp [pointClique]

lemma mem_sharedPointsInBlock {C : Finset (Finset α)} {B : Finset α} {p : α} :
    p ∈ sharedPointsInBlock C B ↔ p ∈ B ∧ 2 ≤ (pointClique C p).card := by
  simp [sharedPointsInBlock]

/-- Two distinct points of one linear core block cannot generate the same nontrivial
point-clique. Otherwise another block in that common clique would share both points with the
original block, contradicting linearity. -/
theorem pointClique_injOn_shared_points {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hCF : C ⊆ F) {B : Finset α} (hB : B ∈ C) :
    Set.InjOn (pointClique C) (sharedPointsInBlock C B) := by
  intro p hp q hq hpq
  change p ∈ sharedPointsInBlock C B at hp
  change q ∈ sharedPointsInBlock C B at hq
  rw [mem_sharedPointsInBlock] at hp hq
  by_contra hne
  have hp2 : 1 < (pointClique C p).card := by omega
  obtain ⟨A,hA,D,hD,hAD⟩ := Finset.one_lt_card.mp hp2
  have hother : ∃ E ∈ pointClique C p, E ≠ B := by
    by_cases hAB : A = B
    · refine ⟨D,hD,?_⟩
      intro hDB
      apply hAD
      rw [hAB,hDB]
    · exact ⟨A,hA,hAB⟩
  obtain ⟨E,hE,hEB⟩ := hother
  have hEp : p ∈ E := (mem_pointClique.mp hE).2
  have hEqset : E ∈ pointClique C q := by
    rwa [hpq] at hE
  have hEq : q ∈ E := (mem_pointClique.mp hEqset).2
  have hBF : B ∈ F := hCF hB
  have hEF : E ∈ F := hCF (mem_pointClique.mp hE).1
  have hpI : p ∈ B ∩ E := Finset.mem_inter.mpr ⟨hp.1,hEp⟩
  have hqI : q ∈ B ∩ E := Finset.mem_inter.mpr ⟨hq.1,hEq⟩
  have hle := linear B hBF E hEF hEB.symm
  have hlt : 1 < (B ∩ E).card := Finset.one_lt_card.mpr ⟨p,hpI,q,hqI,hne⟩
  exact (not_lt_of_ge hle) hlt

/-- Incidence in the dual clique-cover representation equals the number of shared points
in the block. -/
theorem incidenceCliques_card_eq_sharedPoints {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hCF : C ⊆ F) {B : Finset α} (hB : B ∈ C) :
    (incidenceCliques C B).card = (sharedPointsInBlock C B).card := by
  unfold incidenceCliques
  exact Finset.card_image_of_injOn (pointClique_injOn_shared_points linear hCF hB)

/-- Dual incidence of a core block is bounded by the block size. -/
theorem incidenceCliques_card_le_block_card {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hCF : C ⊆ F) {B : Finset α} (hB : B ∈ C) :
    (incidenceCliques C B).card ≤ B.card := by
  rw [incidenceCliques_card_eq_sharedPoints linear hCF hB]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- In the low-clique large-block branch, where all blocks have size at most five, every
core vertex has dual incidence at most five. -/
theorem incidenceCliques_card_le_five {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hsize : ∀ B ∈ F, B.card ≤ 5)
    (hCF : C ⊆ F) {B : Finset α} (hB : B ∈ C) :
    (incidenceCliques C B).card ≤ 5 := by
  exact (incidenceCliques_card_le_block_card linear hCF hB).trans (hsize B (hCF hB))

/-- Distinct point-cliques are linear: they share at most one core block. This is the
dual linearity condition needed for an exact edge clique cover. -/
theorem pointClique_inter_card_le_one {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hCF : C ⊆ F) {p q : α} (hpq : p ≠ q) :
    (pointClique C p ∩ pointClique C q).card ≤ 1 := by
  by_contra hnot
  have hlt : 1 < (pointClique C p ∩ pointClique C q).card := Nat.lt_of_not_ge hnot
  obtain ⟨A,hA,B,hB,hAB⟩ := Finset.one_lt_card.mp hlt
  have hAp : A ∈ pointClique C p := (Finset.mem_inter.mp hA).1
  have hAq : A ∈ pointClique C q := (Finset.mem_inter.mp hA).2
  have hBp : B ∈ pointClique C p := (Finset.mem_inter.mp hB).1
  have hBq : B ∈ pointClique C q := (Finset.mem_inter.mp hB).2
  have hAF : A ∈ F := hCF (mem_pointClique.mp hAp).1
  have hBF : B ∈ F := hCF (mem_pointClique.mp hBp).1
  have hpI : p ∈ A ∩ B := Finset.mem_inter.mpr ⟨(mem_pointClique.mp hAp).2,(mem_pointClique.mp hBp).2⟩
  have hqI : q ∈ A ∩ B := Finset.mem_inter.mpr ⟨(mem_pointClique.mp hAq).2,(mem_pointClique.mp hBq).2⟩
  have hle := linear A hAF B hBF hAB
  have hgt : 1 < (A ∩ B).card := Finset.one_lt_card.mpr ⟨p,hpI,q,hqI,hpq⟩
  exact (not_lt_of_ge hle) hgt

/-- Linear uniqueness of intersection points, without rank restrictions. -/
theorem exists_unique_intersection_point_of_linear {F : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    {A B : Finset α} (hA : A ∈ F) (hB : B ∈ F) (hAB : A ≠ B)
    (hinter : (A ∩ B).Nonempty) :
    ∃! p, p ∈ A ∩ B := by
  have hpos : 0 < (A ∩ B).card := Finset.card_pos.mpr hinter
  have hle := linear A hA B hB hAB
  have hcard : (A ∩ B).card = 1 := by omega
  exact Finset.card_eq_one_iff_existsUnique.mp hcard

/-- The unique point-clique covering an intersecting pair of distinct core blocks.  This is
the exact-cover property of dual point-cliques at the level of one graph edge. -/
theorem exists_unique_pointClique_of_block_pair {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hCF : C ⊆ F)
    {A B : Finset α} (hA : A ∈ C) (hB : B ∈ C) (hAB : A ≠ B)
    (hinter : (A ∩ B).Nonempty) :
    ∃! S : Finset (Finset α),
      (∃ p, S = pointClique C p) ∧ A ∈ S ∧ B ∈ S := by
  have hAF : A ∈ F := hCF hA
  have hBF : B ∈ F := hCF hB
  obtain ⟨p,hpI,hpu⟩ := exists_unique_intersection_point_of_linear linear hAF hBF hAB hinter
  have hpA : p ∈ A := (Finset.mem_inter.mp hpI).1
  have hpB : p ∈ B := (Finset.mem_inter.mp hpI).2
  refine ⟨pointClique C p, ⟨⟨p,rfl⟩, ?_, ?_⟩, ?_⟩
  · rw [mem_pointClique]; exact ⟨hA,hpA⟩
  · rw [mem_pointClique]; exact ⟨hB,hpB⟩
  · intro S hS
    obtain ⟨⟨q,hSq⟩,hAS,hBS⟩ := hS
    have hqA : q ∈ A := (mem_pointClique.mp (hSq ▸ hAS)).2
    have hqB : q ∈ B := (mem_pointClique.mp (hSq ▸ hBS)).2
    have hqI : q ∈ A ∩ B := Finset.mem_inter.mpr ⟨hqA,hqB⟩
    have hqp : q = p := hpu q hqI
    rw [hSq,hqp]

lemma pointClique_nonempty_of_mem_block {C : Finset (Finset α)} {B : Finset α} {p : α}
    (hB : B ∈ C) (hp : p ∈ B) :
    (pointClique C p).Nonempty := by
  refine ⟨B,?_⟩
  rw [mem_pointClique]
  exact ⟨hB,hp⟩

/-- Shared and private points partition a core block. -/
theorem shared_union_private_eq_block {C : Finset (Finset α)} {B : Finset α}
    (hB : B ∈ C) :
    sharedPointsInBlock C B ∪ privatePointsInBlock C B = B := by
  ext p
  simp [mem_sharedPointsInBlock, privatePointsInBlock]
  constructor
  · intro h
    rcases h with h|h <;> exact h.1
  · intro hp
    have hn := pointClique_nonempty_of_mem_block hB hp
    have hpos : 0 < (pointClique C p).card := Finset.card_pos.mpr hn
    by_cases h2 : 2 ≤ (pointClique C p).card
    · left; exact ⟨hp,h2⟩
    · right
      exact ⟨hp, by omega⟩

theorem disjoint_shared_private {C : Finset (Finset α)} {B : Finset α} :
    Disjoint (sharedPointsInBlock C B) (privatePointsInBlock C B) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  rw [mem_sharedPointsInBlock] at hp
  simp [privatePointsInBlock] at hq
  omega

theorem block_card_eq_shared_add_private {C : Finset (Finset α)} {B : Finset α}
    (hB : B ∈ C) :
    B.card = (sharedPointsInBlock C B).card + (privatePointsInBlock C B).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_shared_private (C:=C) (B:=B)),
    shared_union_private_eq_block hB]

/-- Block size decomposes exactly as dual clique-cover incidence plus private points. -/
theorem block_card_eq_incidence_add_private {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hCF : C ⊆ F) {B : Finset α} (hB : B ∈ C) :
    B.card = (incidenceCliques C B).card + (privatePointsInBlock C B).card := by
  rw [block_card_eq_shared_add_private hB,
    incidenceCliques_card_eq_sharedPoints linear hCF hB]

/-- Cost weights used in the lowclique branch: triple cost2, quadruple cost5, quintuple cost9. -/
def blockSizeCost (n : Nat) : Nat := if n ≤ 3 then 2 else if n = 4 then 5 else 9

/-- Minimum number of private points needed to make a block at least a triple. -/
def privateDeficit (incidence : Nat) : Nat := if incidence < 3 then 3 - incidence else 0

lemma blockSizeCost_monotone_small {a b : Nat} (hab : a ≤ b) (hb : b ≤ 5) :
    blockSizeCost a ≤ blockSizeCost b := by
  unfold blockSizeCost
  split_ifs <;> omega

/-- The private-point count is at least the deficit needed to reach triple size. -/
theorem private_points_card_ge_deficit {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hCF : C ⊆ F) {B : Finset α} (hB : B ∈ C)
    (hmin : 3 ≤ B.card) :
    privateDeficit (incidenceCliques C B).card ≤ (privatePointsInBlock C B).card := by
  have hdecomp := block_card_eq_incidence_add_private linear hCF hB
  unfold privateDeficit
  split_ifs <;> omega

/-- Incidence-minimal block-size cost is a lower bound for the actual block cost. -/
theorem incidence_min_cost_le_block_cost {F C : Finset (Finset α)}
    (linear : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card ≤ 1)
    (hCF : C ⊆ F) {B : Finset α} (hB : B ∈ C)
    (hmin : 3 ≤ B.card) (hmax : B.card ≤ 5) :
    blockSizeCost (max 3 (incidenceCliques C B).card) ≤ blockSizeCost B.card := by
  have hle : max 3 (incidenceCliques C B).card ≤ B.card := by
    have hi := incidenceCliques_card_le_block_card linear hCF hB
    omega
  exact blockSizeCost_monotone_small hle hmax

#print axioms private_points_card_ge_deficit
#print axioms incidence_min_cost_le_block_cost

#print axioms block_card_eq_incidence_add_private

#print axioms pointClique_inter_card_le_one
#print axioms exists_unique_intersection_point_of_linear
#print axioms exists_unique_pointClique_of_block_pair

#print axioms pointClique_injOn_shared_points
#print axioms incidenceCliques_card_eq_sharedPoints
#print axioms incidenceCliques_card_le_five

end E19LinearPointClique
