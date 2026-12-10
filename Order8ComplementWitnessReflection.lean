import Order8ComplementCliqueCover

/-!
# Semantic reflection of complement obstruction witnesses

The finite complement scan can use two explicit certificate types: a six-vertex independent
set in the complement, or five complement cliques covering all vertices.  These are the small
semantic reflections of those certificates into primal cliques and colorings.
-/

namespace Order8CriticalCensus

/-- A six-vertex complement independent set is a primal six-clique. -/
theorem isNClique6_of_compl_independent6
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (hcard : S.card = 6)
    (hindep : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ Gᶜ.Adj u v) :
    G.IsNClique 6 S := by
  constructor
  · intro x hx y hy hne
    by_contra hnot
    exact hindep x hx y hy hne ⟨hne,hnot⟩
  · exact hcard

/-- A five-clique finset cover of the complement gives a primal five-coloring. -/
theorem colorable5_of_finsetCliqueCover_compl
    {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : Fin 5 → Finset V)
    (hcover : ∀ v : V, ∃ i : Fin 5, v ∈ C i)
    (hclique : ∀ i : Fin 5, ∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → Gᶜ.Adj u v) :
    G.Colorable 5 := by
  apply colorable_of_indexedCliqueCover_compl
  refine ⟨fun i => C i, ?_, ?_⟩
  · intro v
    obtain ⟨i,hi⟩ := hcover v
    exact ⟨i,hi⟩
  · intro i x hx y hy hne
    exact hclique i x hx y hy hne

#print axioms isNClique6_of_compl_independent6
#print axioms colorable5_of_finsetCliqueCover_compl

end Order8CriticalCensus
