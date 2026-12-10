# Core13 star as signed partial transversals

Status: verified geometric interface plus exact labeled enumeration analysis.  This is not yet a
coloring proof, but it sharpens exactly where the difficulty lies.

## 1. Formalized geometric reduction

`Core13SignedPrototype.lean` (compile rc0, axioms exactly the official three) proves:

1. the six core triples cover all13 vertices;
2. any distinct linearly compatible extension block avoids the center;
3. it contains at most one endpoint from each petal pair.

Therefore each extension block is exactly a signed partial vector on six petal coordinates.
Two extension blocks are linearly compatible exactly when their number of same-sign agreements in
commonly defined coordinates is at most1.  The second statement is not yet implemented in Lean,
but is immediate once a shared vertex is identified with a same-sign agreement.

A direct consequence is the support split:

- in support≤12, core13 cannot occur at all, because the core itself already has support13;
- in support13, extensions add no new support, so the entire problem is internal to the signed
  transversal model.

## 2. Candidate counts

The signed model reproduces the candidate counts exactly:

```text
triples:  C(6,3) 2^3 = 160
quads:    C(6,4) 2^4 = 240
quints:   C(6,5) 2^5 = 192
total                          592
```

Cost residual after the six core triples is11.  The possible nonzero size-count types
`(triples,quads,quints)` are exactly:

```text
(1,0,0) cost2     (2,0,0) cost4     (0,1,0) cost5
(3,0,0) cost6     (1,1,0) cost7     (4,0,0) cost8
(0,0,1) cost9     (2,1,0) cost9     (0,2,0) cost10
(5,0,0) cost10    (1,0,1) cost11    (3,1,0) cost11
```

## 3. Exact labeled family enumeration

A bitset exact enumeration of all pairwise-compatible nonempty families with cost≤11 gives
233,418,832 labeled families, distributed as:

```text
(0,0,1)          192
(0,1,0)          240
(0,2,0)       16,920
(1,0,0)          160
(1,0,1)       19,200
(1,1,0)       28,800
(2,0,0)       11,040
(2,1,0)    1,457,280
(3,0,0)      433,760
(3,1,0)   40,969,920
(4,0,0)   10,801,000
(5,0,0)  179,680,320
```

These are labeled families, not isomorphism classes.  They explain why direct finite enumeration
is not a structural proof.  The star automorphism group has size at most `6! 2^6=46080`, and the
existing canonical certificates compress this to only a few thousand rows, so automorphism/invariant
compression is essential.

## 4. Dominant five-triple coordinate-degree census

For the dominant `(5,0,0)` case, coordinate replication is the number of extension triples using
each petal coordinate.  The exact labeled-family distribution by sorted coordinate-degree vector
has only26 keys.  The leading ones are:

```text
433221   55,802,880   31.06%
333222   32,135,680   17.88%
333321   21,565,440   12.00%
432222   21,473,280   11.95%
443211    9,054,720    5.04%
433311    7,802,880    4.34%
442221    7,418,880    4.13%
433320    5,875,200    3.27%
532221    5,713,920    3.18%
443220    3,260,160    1.81%
```

The full raw output is `/tmp/star5_degdist.txt` locally.  This coordinate census ignores signs and
vertex-level split, so it is only a first invariant layer; it is not enough for isomorphism
classification.

## 5. Mathematical significance

The dominant case is extremely rigid:

```text
six petal triples + five signed transversal triples.
```

There are15 extension incidences over six coordinates, average replication2.5.  A coordinate of
replication r has its mass split between its two signs; vertex-level replication is what controls
residual uncovered degree and matching demand.  Thus a structural proof should stratify first by
coordinate degree vector, then by sign-split vector, rather than enumerate labeled blocks.

## 6. Current proof target

The remaining hard part is not the signed reduction.  It is one of the following:

1. a colored b-matching/SDR theorem for the dominant five-triple case;
2. a round-robin alignment theorem exploiting the small coordinate/sign-split invariant space;
3. a partial-edge-coloring completion theorem specialized to these signed transversal cliques.

The first two look more promising than a generic completion theorem.  The exact census above
provides the invariant stratification needed for either route.
