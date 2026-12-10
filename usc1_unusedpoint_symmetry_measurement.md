# Unused-point symmetry pruning for USC1 closure

A simple exact symmetry is available during child enumeration: primal points outside the current
support can be permuted arbitrarily while fixing every existing block pointwise.  Therefore, if a
new block uses `k` currently unused points, it suffices to try the representative in which those
are the first `k` unused points.  Other choices are exact-isomorphic children.  This is a sound
generation/closure prune, not a heuristic and not canonicalization.

Measured closure result:

```text
transitions: 17,834,213 -> 16,462,294
missing:     0
scans:        2,390,043 ->  2,017,324
exact tests:  2,130,227 ->  1,757,508
```

The shallow layers collapse dramatically (depth1 transitions 2879 ->36), but the total reduction
is modest because the dominant depth9/10 states already have support close to13 and therefore few
unused points.  Full-state stabilizer orbits could in principle reduce more transitions, but they
add automorphism/group computation complexity; unused-point symmetry alone does not solve kernel
execution volume.
