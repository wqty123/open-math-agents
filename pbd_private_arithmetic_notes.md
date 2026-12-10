# PBD6 exact-cover and private-placement arithmetic

This note isolates the finite arithmetic behind the 15 six-clique core
representatives used by the anchored saturation certificates.  It is intended
as the proof blueprint for the remaining clique-base-case kernel gap.

## Cost convention

The cost of a large block of size `s` is its covered-pair contribution

```text
cost(s) = binom(s,2) - 1
```

hence `cost(3)=2`, `cost(4)=5`, and `cost(5)=9`.  Earlier informal notes that
used `s-1` understate quads/size-five blocks and must not be used.

## Dual exact-cover reduction

Let `B0,...,B5` be six pairwise-intersecting large blocks in a linear
hypergraph.  For every vertex `v`, define its dual replication set

```text
D(v) = { i : v ∈ B_i } ⊆ {0,...,5}.
```

Vertices with `|D(v)| ≥ 2` give dual blocks.  Because the original hypergraph
is linear, two original blocks meet in at most one vertex; because they form a
six-clique, every pair meets exactly once.  Therefore the dual blocks of size at
least two form an exact cover of the 15 unordered pairs of `{0,...,5}`: a
PBD(6) on the six block labels.  Vertices with `|D(v)|=1` are private and only
change block sizes/support, not the pairwise intersection pattern.

A direct exact-cover enumeration over the 57 subsets of size `2..6` gives:

```text
labeled exact covers:       353
unlabeled S6 orbit types:    10
```

The ten canonical types are:

```text
T0  all 15 pairs
T1  pairs inside {0,1,2}; pairs from {0,1,2} to 3,4;
    pairs from {0,1,2} to 5 except {3,5},{4,5}; plus {3,4,5}
T2  all pairs among/inside {0,1} cross structure plus {2,3,4,5}
T3  mixed pair/triple exact cover with two triples
T4  mixed exact cover with three disjoint-ish triples
T5  mixed pair/triple exact cover
T6  {0,1},{0,2},{0,3},{0,4},{0,5},{1,2,3,4,5}
T7  {0,1},{0,2},{0,3},{1,4},{2,4},{3,4},{1,2,3,5},{0,4,5}
T8  {0,1},{2,3},{0,2,4},{1,3,4},{1,2,5},{0,3,5},{4,5}
T9  {0,1,2,3,4,5}
```

For kernel work these should be stored as explicit bitmask lists rather than in
prose.  The important point is that completeness is a finite exact-cover
theorem; no nauty/canonical-parent claim is involved.

## Private-placement enumeration

For a fixed dual type let `q_i` be the number of dual blocks containing label
`i`, and let `p_i ≥ 0` be the number of private vertices in original block
`B_i`.  Then

```text
|B_i| = q_i + p_i
3 ≤ |B_i| ≤ 5
totalCost = Σ_i cost(q_i+p_i)
unionSize = repSupport + Σ_i p_i
unionSize ≤ 13
```

where `repSupport` is the number of dual blocks in the exact-cover type.  All
`6^6` private count vectors can be enumerated, then quotiented by the
stabilizer of the dual type.  The results are:

| dual type | dual degree vector `q` | rep support | raw/orbit count before exclusions | viable orbits |
|---|---|---:|---:|---:|
| T0 | `(5,5,5,5,5,5)` | 15 | 0/0 | 0 |
| T1 | `(5,5,5,4,4,4)` | 13 | 0/0 | 0 |
| T2 | `(5,5,3,3,3,3)` | 10 | 0/0 | 0 |
| T3 | `(5,4,4,4,4,3)` | 11 | 0/0 | 0 |
| T4 | `(4,4,4,3,3,3)` | 9 | 1/1 | 1 |
| T5 | `(4,4,4,4,4,4)` | 11 | 0/0 | 0 |
| T6 | `(5,2,2,2,2,2)` | 6 | 6/2 | 2 |
| T7 | `(4,3,3,3,4,2)` | 8 | 7/4 | 3 after exclusion |
| T8 | `(3,3,3,3,3,3)` | 7 | 78/10 | 8 after exclusion |
| T9 | `(1,1,1,1,1,1)` | 1 | 1/1 | 1 |

Total before terminal-viability exclusion: 18 orbits.  Exactly three have
`cost=22` and `union=10`:

```text
T7 sizes (4,3,3,3,5,3)
T8 sizes (3,3,3,3,4,5), first private-placement orbit
T8 sizes (3,3,3,4,3,5), second private-placement orbit
```

They cannot occur in a support-valid terminal row under the reduced-leaf
hypotheses: their own union is only 10, while terminal support must be at least
12; yet every additional large block costs at least 2, so any extension already
has cost at least `22+2=24`, above the cap 23.  Removing exactly these three
orbits leaves 15 viable orbits.

The 15 representatives used by the saturation package match those orbits as
follows:

| core | dual type | block sizes | correct cost | union |
|---|---:|---|---:|---:|
| core0 | T8 | 3,3,3,3,3,3 | 12 | 7 |
| core1 | T8 | 3,3,3,3,4,4 | 18 | 9 |
| core2 | T8 | 3,3,3,3,4,4 | 18 | 9 |
| core3 | T4 | 3,3,3,4,4,4 | 21 | 9 |
| core4 | T7 | 3,3,3,3,4,4 | 18 | 9 |
| core5 | T8 | 3,3,3,4,4,4 | 21 | 10 |
| core6 | T8 | 3,3,3,4,4,4 | 21 | 10 |
| core7 | T8 | 3,3,3,4,4,4 | 21 | 10 |
| core8 | T8 | 3,3,3,3,3,5 | 19 | 9 |
| core9 | T8 | 3,3,3,3,3,4 | 15 | 8 |
| core10 | T6 | 3,3,3,3,4,5 | 22 | 12 |
| core11 | T7 | 3,3,3,4,4,4 | 21 | 10 |
| core12 | T7 | 3,3,3,4,4,4 | 21 | 10 |
| core13 | T9 | 3,3,3,3,3,3 | 12 | 13 |
| core14 | T6 | 3,3,3,3,3,5 | 19 | 11 |

In particular, different cores with the same size multiset are distinguished by
non-isomorphic private placement relative to the dual PBD type.

## Kernel-certificate shape

A compact kernel certificate can use three independent pieces.

1. **PBD exact-cover completeness checker.**  A small verified exact-cover
   procedure over subsets of `Fin 6`; the output is the ten-type table.  This
   procedure has only 353 labeled solutions and does not need graph
   canonicalization.
2. **Private arithmetic checker.**  For each of the ten types, enumerate
   `p ∈ {0,...,5}^6` and quotient only by the finitely many stabilizer
   permutations of that type.  Output the 18 raw arithmetic orbits and the
   three exclusions.
3. **Representative isomorphism witnesses.**  For each surviving arithmetic
   orbit, one explicit permutation identifies its canonical realization with
   the fixed `core0..core14` representative used in the saturation files.

This separation avoids certifying the large forward enumeration.  The remaining
mathematical glue is reduced-leaf support/cost/max-size: block sizes are in
`{3,4,5}`, total cost is at most23, support means big-block union and is at
least12, and every additional large block costs at least2.
