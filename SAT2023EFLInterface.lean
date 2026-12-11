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

The only additional mathematical input is the elementary fact that a linear
hypergraph on 13 vertices whose edges have size at least 2 has at most `C(13,2)=78`
edges.  It is isolated as `hpairmax` rather than smuggled into the SAT statement.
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
    (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, 12 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card

/-- Proposition 9 of Kirchweger–Peitl–Szeider, specialized to `n=13`.
If an ordinary linear-space counterexample exists, reduction produces a reduced
linear-space counterexample with at least as many hyperedges. -/
def SAT2023Proposition9Reduction : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → ¬ EdgeColorable13 L →
    ∃ L' : Finset (Finset (Fin 13)),
      LinearSpace13 L' ∧ IsReduced12 L' ∧ L.card ≤ L'.card ∧ ¬ EdgeColorable13 L'

/-- The `n=13`, `55≤m≤78` part of Theorem 14 of Kirchweger–Peitl–Szeider.
This is deliberately the reduced `EFL'` statement, not the ordinary EFL statement. -/
def SAT2023Theorem14N13Dense : Prop :=
  ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → IsReduced12 L →
    55 ≤ L.card → L.card ≤ 78 → EdgeColorable13 L

/-- Combine Theorem 14 with the Proposition 9 reduction.  The dense-range ordinary
EFL conclusion follows by contradiction: any counterexample would reduce to a
reduced counterexample whose edge count still lies in `[55,78]`. -/
theorem efl13_dense_of_sat2023
    (hpairmax : ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → L.card ≤ 78)
    (hprop9 : SAT2023Proposition9Reduction)
    (hthm14 : SAT2023Theorem14N13Dense)
    (L : Finset (Finset (Fin 13))) (hL : LinearSpace13 L) (hm : 55 ≤ L.card) :
    EdgeColorable13 L := by
  classical
  by_contra hno
  obtain ⟨L', hL', hred, hge, hno'⟩ := hprop9 L hL hno
  have hm' : 55 ≤ L'.card := le_trans hm hge
  have hle' : L'.card ≤ 78 := hpairmax L' hL'
  exact hno' (hthm14 L' hL' hred hm' hle')

/-- If the SAT 2023 dense-range theorem and its reduction are available, the exact
finite dense H4 leaf follows immediately.  All additional dense-H4 hypotheses are
irrelevant once the input is already a complete linear space with at least 55 lines. -/
theorem finiteDenseH4_of_sat2023
    (hpairmax : ∀ L : Finset (Finset (Fin 13)), LinearSpace13 L → L.card ≤ 78)
    (hprop9 : SAT2023Proposition9Reduction)
    (hthm14 : SAT2023Theorem14N13Dense) :
    FiniteDenseH4 := by
  intro L hsize hlin hcov hmax5 hcard55 hm6 hm11 hsupport12 hcore hpairdeg4 hnosharp
  exact efl13_dense_of_sat2023 hpairmax hprop9 hthm14 L ⟨hsize, hlin, hcov⟩ hcard55

#print axioms efl13_dense_of_sat2023
#print axioms finiteDenseH4_of_sat2023

end SAT2023EFLInterface
