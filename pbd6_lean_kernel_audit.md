# PBD6 scan Lean kernel prototype audit

`PBD6ScanKernelProto.lean` embeds the complete P6T1 preorder exact-cover tree as a nested Lean
inductive object and evaluates the branching checker with `decide`.

Independent check after appending `#print axioms pbd6_scan_valid`:

```text
rc0
'pbd6_scan_valid' depends on axioms: [propext]
```

This is inside the official allowed axiom set (`propext`, `Classical.choice`, `Quot.sound`), though
it is weaker than the axiom-free SF-DEL1 prototype.  The dependency comes from the fast
`Nat.testBit/Nat.land` encoding.  An arithmetic-bit version avoids that dependency in principle,
but the straightforward version exceeded default elaboration heartbeats; it has not yet been
optimized.

## What the prototype validates

For every branch node it recomputes:

1. the first uncovered index pair;
2. all subset options containing that pair;
3. pair-disjointness from the covered-pair mask;
4. exact equality between recomputed options and stored child keys;
5. recursive child covered masks/depths.

Leaves and dead nodes must have the correct status and no children.  Since the embedded tree is the
full preorder expansion, kernel success means the certificate's branching trie is internally exact.

## Current limitations

- `subsetList` is embedded as data.  Its exhaustive enumeration as all57 subsets of sizes2..6 is
  checked by the Python verifier, but not yet proved inside Lean.
- This validates exact-cover enumeration only.  It does not validate private filler arithmetic,
  joint canonical orbits, cost/support filtering, or the fifteen-core mapping.
- The Lean object is a nested-tree representation of the binary certificate, not yet a binary
  parser.  That is acceptable as a kernel prototype but not the final artifact format.
- `maxHeartbeats 10000000` is required for the current `decide` evaluation.
