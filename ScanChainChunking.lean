import E19m.SIScanInsertionBridge

/-!
# Chain-explicit scan chunking interface

This interface shows how scan evidence can cross an OMA propositional dependency without
a catalog type: the dependency only states the existence of an insertion chain, and the
terminal side eliminates that existential inside a proof of a `Prop`.
-/

namespace ScanChainChunking

abbrev Fam := Finset (Finset (Fin 13))
abbrev Row := Finset (Fin 13)

/-- Ordered insertion-chain correctness for an abstract one-row scan predicate.
The family after the first `i` rows is the image of the prefix `{j | j < i}`. -/
def IsInsertionChain (StepOK : Fam → Row → Prop) (W : Fam) {n : ℕ}
    (f : Fin n → Row) : Prop :=
  Function.Injective f ∧ n ≤ 11 ∧
  (∀ i : Fin n,
    StepOK ((Finset.univ.filter fun j : Fin n => j < i).image f) (f i)) ∧
  W = Finset.univ.image f

/-- Chain-explicit chunked scan closure.  `chunkOf` is intentionally abstract here;
in production it must be a primitive arithmetic hash of an initial segment of `f`.
`ChainCanonical` is the abstraction of the type0/discovery-chain restriction: it keeps
leaf enumeration from having to cover every legal insertion ordering.  No catalog,
cursor, artifact key, or state identifier occurs in the interface. -/
theorem chunked_coloring_of_scanChains
    (Valid Coloring : Fam → Prop)
    (StepOK : Fam → Row → Prop)
    (M : ℕ) (hM : 0 < M) (chunkOf : {n : ℕ} → (Fin n → Row) → ℕ)
    (ChainCanonical : Fam → (n : ℕ) → (Fin n → Row) → Prop)
    (hscan : ∀ W, Valid W → ∃ n f,
      IsInsertionChain StepOK W (n:=n) f ∧ ChainCanonical W n f)
    (hchunks : ∀ r : Fin M, ∀ W n (f : Fin n → Row),
      Valid W → IsInsertionChain StepOK W f → ChainCanonical W n f →
      chunkOf f % M = r.val → Coloring W) :
    ∀ W, Valid W → Coloring W := by
  intro W hvalid
  obtain ⟨n,f,hchain,hcanon⟩ := hscan W hvalid
  exact hchunks ⟨chunkOf f % M, Nat.mod_lt _ hM⟩ W n f hvalid hchain hcanon rfl

#print axioms chunked_coloring_of_scanChains

end ScanChainChunking
