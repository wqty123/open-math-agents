# VFEC0003 concept: mixed optional-support degree-sum certificates

This is a design sketch, not a frozen binary format.

A certificate lane fixes a target composition `(x3,x4,x5)` on 13 ambient vertices.  States are
linear big-line systems whose lines have size 3, 4, or 5 and whose size counts do not exceed the
target.  Vertices of degree zero are optional rather than required to enter the support.

For remaining counts `(r3,r4,r5)` after a proposed extension, define `I=3r3+4r4+5r5`.  Let `w0`
be the mask of currently zero-degree vertices and `w1` the mask of degree-one vertices.  For a
proposed line `t`, completion viability is

```
|w1| + |t∩w0| - |t∩w1| <= I.
```

This is the total leafless-deficit condition.  The separate pointwise condition is redundant in
this setting because each positive-degree vertex has deficit at most one.

The recommended deletion signature for kernel replay is not the expensive second-order nested
signature.  Use the sum of endpoint degrees in the child as a first implementation target.
It is isomorphism invariant and locally computable.  Ties are all accepted, so the max-deletion
induction remains sound.  For a legal added line `t`, an existing line has child degree-sum
unchanged if it is disjoint from `t` and increased by one if it intersects `t` (intersection in
more than one vertex is illegal).  This makes the predicate suitable for bit-sliced evaluation.

Completeness follows by deleting a maximum-signature line from a completable object.  The parent
remains completable; the reverse extension is legal, viable, and maximal/tied-maximal.  Terminal
states have exact target composition and no positive-degree vertex of degree one.  Zero-degree
vertices are simply outside the realized support.

The verifier should use bitparallel candidate masks rather than scalar candidate loops.  For
pure triples there are only 286 candidates; for mixed lines there are 2288.  Candidate
containment/conflict tables can be global constants.  The format should store transition edges
explicitly enough that positive transport is cheap, while negative filter correctness is
validated by bitvector equality rather than list alignment.
