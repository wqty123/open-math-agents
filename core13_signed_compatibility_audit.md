# Core13 signed-compatibility prototype audit

`Core13SignedCompatibility.lean` compiles locally with `lake env lean` rc0.  After appending
`#print axioms`, the key theorems report exactly the official allowed axioms:

```text
'E19Core13SignedCompat.agreement_count_le_one_of_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
'E19Core13SignedCompat.exists_petal_vertex_of_ne_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

The file kernelizes the essential forward direction of signed compatibility: two same-sign
agreements at distinct petal coordinates produce two distinct shared vertices, contradicting
linearity.  It also proves that every nonzero vertex has a petal coordinate/sign representation,
which is the shared-vertex-to-agreement direction.

Still missing for a literally packaged iff theorem is the cardinality-level statement
`#agreements = #(A∩B)` or its Boolean/checker equivalent.  Mathematically it follows from
unique petal coordinates, but the current artifact only proves the logical ingredients.
