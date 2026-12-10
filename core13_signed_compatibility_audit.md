# Core13 signed compatibility audit

`Core13SignedCompatibility.lean` now contains the full cardinality-level compatibility
equivalence for signed-transversal blocks:

```lean
theorem linear_iff_no_two_agreements
    (A B : Finset (Fin 13))
    (hA0 : (0 : Fin 13) ∉ A)
    (hAtrans : ∀ i : Fin 6, ¬ (petalLo i ∈ A ∧ petalHi i ∈ A)) :
    (A ∩ B).card ≤ 1 ↔
      ∀ i j : Fin 6, i ≠ j →
        ¬ ((∃ s : Bool, petalVertex i s ∈ A ∧ petalVertex i s ∈ B) ∧
           (∃ s : Bool, petalVertex j s ∈ A ∧ petalVertex j s ∈ B))
```

Thus, after the center-avoidance/transversal hypotheses supplied by
`Core13SignedPrototype.lean`, pairwise linear compatibility is exactly the signed-vector rule:
two distinct petal coordinates cannot both have same-sign agreements.

This closes the logical gap previously noted in the prototype audit.  It is still a fixed
six-petal/core13 component; the universal-star generalization needs a variable number of petals
and a generalized finite-type interface.
