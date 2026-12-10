# USC1 invariant-refinement measurement

I tested an independent color-refinement/WL-style incidence invariant in the closure verifier.
It is still only a performance hint: exact backtracking isomorphism decides all merges, so hash
collisions cannot affect soundness.

Result on the same unified smart census:

```text
transitions: 17,834,213
missing:     0
scans:        2,390,043   (baseline 2,591,239)
exact tests:  2,130,227   (baseline 2,331,423)
runtime:      about15.7s on this VM (not directly comparable across machines)
```

Thus stronger invariants give only a small constant-factor reduction.  They do not solve the
kernel execution-volume problem.  The dominant kernel obstruction remains the17.8m child
enumeration plus coloring/horizon checks, not isomorphism storage or canonicalization trust.
