# Core13 signed-transversal prototype audit

`Core13SignedPrototype.lean` compiles locally with `lake env lean` rc0.  After appending
`#print axioms`, the key theorems report exactly the official allowed axioms:

```text
'E19Core13SignedProto.signed_transversal_interface' depends on axioms:
[propext, Classical.choice, Quot.sound]
'E19Core13SignedProto.core13_support_univ' depends on axioms:
[propext, Classical.choice, Quot.sound]
```

The prototype proves the semantic geometric part of the star-core reduction:

1. the six core triples cover all13 vertices (`core13_support_univ` proved by finite computation);
2. any block distinct from the six core triples and linearly compatible with them cannot contain
   the center;
3. such a block cannot contain both endpoints of any petal pair.

Thus every extension block is exactly a signed transversal over six petal coordinates.  This is
the Lean-facing justification for the signed-partial-transversal model.  It does not yet formalize
the signed compatibility relation between two extension blocks or the cost/family enumeration.
