import FiniteH4ExactLeafInterface

/-!
# SAT 2023 EFL interface for finite dense H4

This file separates the published computational theorem from the reduction logic.

Kirchweger–Peitl–Szeider, SAT 2023, Theorem 14, does **not** directly state the
ordinary EFL theorem for every linear space in the dense range.  It states the
`EFL'` theorem for `(n−1)`-reduced linear spaces.  Proposition 9 is the reduction
from an ordinary counterexample to a reduced counterexample with at least as many
hyperedges.  The interface below keeps those two inputs separate, so no reduction
step is hidden inside the computational theorem.

The elementary upper bound of `C(13,2)=78` edges is proved below as
`card_le_78_of_linearSpace13`, so it is not an external hypothesis.
-/

namespace SAT2023EFLInterface

open FiniteH4ExactLeafInterface

/-- Proper edge-coloring of a linear space on thirteen points with thirteen colors. -/
def EdgeColorable13 (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- The paper's linear-space hypotheses, specialized to thirteen vertices. -/
def LinearSpace13 (L : Finset (Finset (Fin 13))) : Prop :=
  (∀ a ∈ L, 2 ≤ a.card) ∧
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) ∧
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)

/-- `(n−1)`-reduced at `n=13`: all large edges belong to a selected intersection
subgraph of minimum degree at least 12.  Pair edges may or may not be selected. -/
def IsReduced12 (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ S ⊆ L,
    S.Nonempty ∧
    (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, 12 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card

/-- Proposition 9 of Kirchweger–Peitl–Szeider, specialized to `n=13`.
If an ordinary linear-space counterexample exists, reduction produces a reduced
linear-space counterexample with at least as many hyperedges. -/
def SAT2023Proposition9Reduction : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → ¬ EdgeColorable13 L →
    ∃ L' : Finset (Finset (Fin 13)),
      LinearSpace13 L' ∧ IsReduced12 L' ∧ L.card ≤ L'.card ∧ ¬ EdgeColorable13 L'

/-- The stronger reducedness notion directly matching the intended SMS search for a
chromatic-index lower bound of 14 on 13 vertices. -/
def IsReduced13 (L : Finset (Finset (Fin 13))) : Prop :=
  ∃ S ⊆ L,
    S.Nonempty ∧
    (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card

/-- Strong dense-range computational theorem: every degree-13-reduced linear space with
13 vertices and 55–78 hyperedges is 13-edge-colorable.  This is the version closest to the
`--selectCriticalSubgraph 14` SMS encoding. -/
def SAT2023Theorem14N13DenseStrong : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → IsReduced13 L →
    55 ≤ L.card → L.card ≤ 78 → EdgeColorable13 L

/-- The `n=13`, `55≤m≤78` part of Theorem 14 of Kirchweger–Peitl–Szeider.
This is deliberately the reduced `EFL'` statement, not the ordinary EFL statement. -/
def SAT2023Theorem14N13Dense : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → IsReduced12 L →
    55 ≤ L.card → L.card ≤ 78 → EdgeColorable13 L

theorem card_le_78_of_linearSpace13 (L : Finset (Finset (Fin 13)))
    (hL : LinearSpace13 L) : L.card ≤ 78 := by
  classical
  obtain ⟨hsize, hlin, -⟩ := hL
  have hdisj : (↑L : Set (Finset (Fin 13))).PairwiseDisjoint
      (fun a => a.powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint (a.powersetCard 2) (b.powersetCard 2)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    rw [Finset.mem_powersetCard] at hpa hpb
    have hsub : p ⊆ a ∩ b := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨hpa.1 hx, hpb.1 hx⟩
    have hcard : 2 ≤ (a ∩ b).card := by
      rw [← hpa.2]
      exact Finset.card_le_card hsub
    have hle := hlin a ha b hb hab
    omega
  have hcardT : (L.biUnion fun a => a.powersetCard 2).card = ∑ a ∈ L, (a.powersetCard 2).card := by
    exact Finset.card_biUnion hdisj
  have hleT : L.card ≤ (L.biUnion fun a => a.powersetCard 2).card := by
    rw [hcardT, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum ?_
    intro a ha
    rw [Finset.card_powersetCard]
    have hpos := Nat.choose_pos (hsize a ha)
    omega
  have hTsub : (L.biUnion fun a => a.powersetCard 2) ⊆ Finset.univ.powersetCard 2 := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨a, -, hpa⟩ := hp
    rw [Finset.mem_powersetCard] at hpa ⊢
    exact ⟨Finset.subset_univ _, hpa.2⟩
  have hUcard : (Finset.univ.powersetCard 2 : Finset (Finset (Fin 13))).card = 78 := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]
  have hTle : (L.biUnion fun a => a.powersetCard 2).card ≤ 78 := by
    rw [← hUcard]
    exact Finset.card_le_card hTsub
  exact le_trans hleT hTle

/-- Combine Theorem 14 with the Proposition 9 reduction.  The dense-range ordinary
EFL conclusion follows by contradiction: any counterexample would reduce to a
reduced counterexample whose edge count still lies in `[55,78]`. -/
theorem efl13_dense_of_sat2023
    (hprop9 : SAT2023Proposition9Reduction)
    (hthm14 : SAT2023Theorem14N13Dense)
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L) (hm : 55 ≤ L.card) :
    EdgeColorable13 L := by
  classical
  by_contra hno
  obtain ⟨L', hL', hred, hge, hno'⟩ := hprop9 L hL hno
  have hm' : 55 ≤ L'.card := le_trans hm hge
  have hle' : L'.card ≤ 78 := card_le_78_of_linearSpace13 L' hL'
  exact hno' (hthm14 L' hL' hred hm' hle')



/-- Direct reduction for the exact finite dense H4 leaf using the stronger SMS-encoding
form of the computation.  This needs no reduction theorem at all: the critical-core degree
in finite dense H4 is exactly 13. -/
theorem finiteDenseH4_of_sat2023_strong
    (hstrong : SAT2023Theorem14N13DenseStrong) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  obtain ⟨S, hsub, hlarge, hdeg, hcardS, -, -⟩ := hcore
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hred : IsReduced13 L := ⟨S, hsub, hne, hlarge, hdeg⟩
  exact hstrong L ⟨hsize, hlin, hcov⟩ hred hcard55
    (card_le_78_of_linearSpace13 L ⟨hsize, hlin, hcov⟩)

/-- Direct reduction for the exact finite dense H4 leaf.  Its critical-core hypothesis
already supplies a selected family containing all large lines with intersection degree at
least 13, hence in particular at least 12.  Thus the input is already `(13−1)`-reduced and
Theorem 14 applies directly; Proposition 9 and the `m′≥m` reduction are unnecessary here. -/
theorem finiteDenseH4_of_sat2023_direct
    (hthm14 : SAT2023Theorem14N13Dense) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  obtain ⟨S, hsub, hlarge, hdeg, hcardS, -, -⟩ := hcore
  have hne : S.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hred : IsReduced12 L := by
    refine ⟨S, hsub, hne, hlarge, ?_⟩
    intro a ha
    have hd := hdeg a ha
    omega
  exact hthm14 L ⟨hsize, hlin, hcov⟩ hred hcard55
    (card_le_78_of_linearSpace13 L ⟨hsize, hlin, hcov⟩)

/-- If the SAT 2023 dense-range theorem and its reduction are available, the exact
finite dense H4 leaf follows immediately.  All additional dense-H4 hypotheses are
irrelevant once the input is already a complete linear space with at least 55 lines. -/
theorem finiteDenseH4_of_sat2023
    (hprop9 : SAT2023Proposition9Reduction)
    (hthm14 : SAT2023Theorem14N13Dense) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  exact efl13_dense_of_sat2023 hprop9 hthm14 L ⟨hsize, hlin, hcov⟩ hcard55

#print axioms efl13_dense_of_sat2023
#print axioms finiteDenseH4_of_sat2023_strong
#print axioms finiteDenseH4_of_sat2023_direct
#print axioms finiteDenseH4_of_sat2023

end SAT2023EFLInterface
