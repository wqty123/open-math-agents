import Order8CriticalGraphBridge

/-!
# Coloring as clique cover of the complement

This is the graph-level duality step of the order-eight critical census: a proper coloring of
`G` is exactly a cover of all vertices by cliques of the complement `Gᶜ`, indexed by colors.
-/

namespace Order8CriticalCensus

open SimpleGraph

variable {V : Type*}

/-- A `k`-indexed clique cover of a graph: every vertex belongs to one indexed clique.  Empty
cliques are permitted, so this means a cover by at most `k` nonempty cliques. -/
def IndexedCliqueCover (H : SimpleGraph V) (k : Nat) : Prop :=
  ∃ f : Fin k → Set V,
    (∀ v : V, ∃ i : Fin k, v ∈ f i) ∧
    ∀ i : Fin k, H.IsClique (f i)

/-- Any color class of a proper coloring of `G` is a clique in the complement. -/
theorem isClique_compl_colorClass {G : SimpleGraph V} {k : Nat}
    (C : G.Coloring (Fin k)) (c : Fin k) :
    Gᶜ.IsClique (C.colorClass c) := by
  intro v hv w hw hne
  constructor
  · exact hne
  · intro hadj
    exact C.valid hadj (hv.trans hw.symm)

/-- A proper `k`-coloring of `G` gives a `k`-indexed clique cover of `Gᶜ`. -/
theorem indexedCliqueCover_compl_of_colorable {G : SimpleGraph V} {k : Nat}
    (hc : G.Colorable k) : IndexedCliqueCover Gᶜ k := by
  obtain ⟨C⟩ := hc
  refine ⟨fun c => C.colorClass c, ?_, ?_⟩
  · intro v
    exact ⟨C v, rfl⟩
  · intro c
    exact isClique_compl_colorClass C c

/-- Conversely, a `k`-indexed clique cover of `Gᶜ` gives a proper `k`-coloring of `G`. -/
theorem colorable_of_indexedCliqueCover_compl {G : SimpleGraph V} {k : Nat}
    (hcover : IndexedCliqueCover Gᶜ k) : G.Colorable k := by
  classical
  obtain ⟨f,hcov,hclique⟩ := hcover
  let color : V → Fin k := fun v => Classical.choose (hcov v)
  have hcolor : ∀ v, v ∈ f (color v) := fun v => Classical.choose_spec (hcov v)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro v w hadj hceq
  have hv := hcolor v
  have hw : w ∈ f (color v) := by
    simpa [hceq] using hcolor w
  have hne : v ≠ w := G.ne_of_adj hadj
  have hcomp : Gᶜ.Adj v w := hclique (color v) hv hw hne
  exact hcomp.2 hadj

/-- Coloring/clique-cover duality, packaged as an iff. -/
theorem colorable_iff_indexedCliqueCover_compl {G : SimpleGraph V} {k : Nat} :
    G.Colorable k ↔ IndexedCliqueCover Gᶜ k :=
  ⟨indexedCliqueCover_compl_of_colorable, colorable_of_indexedCliqueCover_compl⟩

#print axioms isClique_compl_colorClass
#print axioms indexedCliqueCover_compl_of_colorable
#print axioms colorable_of_indexedCliqueCover_compl
#print axioms colorable_iff_indexedCliqueCover_compl

end Order8CriticalCensus
