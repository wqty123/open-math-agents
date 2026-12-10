import Order8CanonicalDecompositionFromPerm
import Order8ComplementWitnessReflection

/-!
# Outcome interface for the finite complement census

This is the exact semantic boundary a bitmask census certificate can target.  For the
complement of the primal intersection graph, every scanned graph must produce one of three
outcomes: an independent-six witness, a five-clique-cover witness, or a permutation witness
for canonical `C5+3K1`.  The first two outcomes contradict the critical-core assumptions;
the third yields the labelled decomposition consumed by the lowclique obstruction.
-/

namespace Order8CriticalCensus

/-- Semantic outcome of scanning the complement of a primal order-eight graph. -/
inductive CriticalComplementOutcome (G : SimpleGraph (Fin 8)) : Type
  | independent6 (S : Finset (Fin 8))
      (hcard : S.card = 6)
      (hindep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Gᶜ.Adj u v)
  | cover5 (C : Fin 5 → Finset (Fin 8))
      (hcover : ∀ v : Fin 8, ∃ i : Fin 5, v ∈ C i)
      (hclique : ∀ i : Fin 5, ∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → Gᶜ.Adj u v)
  | canonical (π : Fin 8 ≃ Fin 8)
      (hiso : ∀ i j : Fin 8, i ≠ j →
        (Gᶜ.Adj i j ↔ canonicalComplementAdj (π i) (π j) = true))

/-- Under no-`K6` and non-five-colorability, a census outcome collapses to the canonical
`C5+3K1` decomposition of the complement. -/
def c5IsolatedDecomposition_of_criticalComplementOutcome
    (G : SimpleGraph (Fin 8))
    (hfree : G.CliqueFree 6) (hnot5 : ¬ G.Colorable 5)
    (out : CriticalComplementOutcome G) :
    C5IsolatedDecomposition Gᶜ := by
  cases out with
  | independent6 S hcard hindep =>
      exact False.elim (hfree S (isNClique6_of_compl_independent6 G S hcard hindep))
  | cover5 C hcover hclique =>
      exact False.elim (hnot5 (colorable5_of_finsetCliqueCover_compl G C hcover hclique))
  | canonical π hiso =>
      exact c5IsolatedDecompositionOfCanonicalPerm Gᶜ π hiso

#print axioms c5IsolatedDecomposition_of_criticalComplementOutcome

end Order8CriticalCensus
