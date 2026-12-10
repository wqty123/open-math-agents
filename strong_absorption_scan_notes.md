# Strong absorption scan: all canonical terminal rows have vacuous-forest MAF witnesses

Status: major computational/structural finding, 2026-12-10.

## Exact scan result

I scanned every canonical `chrom6_biglines_d*.txt` terminal row independently of
split coloring, Hindman labeling, or round-robin templates.  For each row I:

1. computed a minimum proper coloring of the large-block intersection graph;
2. used CP-SAT to seek color-indexed pair-edge matchings `N_c`;
3. required every pair edge in `N_c` to avoid the support of every large block
   of color `c`;
4. required each `N_c` to be a matching and all colors to use disjoint pair
   edges;
5. imposed the **strict** residual bound `deg_rem(v) <= 12-k`, where `k` is the
   number of large-block colors.

The strict bound is one stronger than the Fournier requirement
`k+deg_rem(v) <= 13`.  Consequently no vertex can be saturated, so the forest
condition is vacuous.

Results:

| depth | rows | k=6 | k=7 | failures |
|---|---:|---:|---:|---:|
| 6 | 2 | 2 | 0 | 0 |
| 7 | 61 | 61 | 0 | 0 |
| 8 | 606 | 602 | 4 | 0 |
| 9 | 1,210 | 1,184 | 26 | 0 |
| 10 | 14,853 | 14,662 | 191 | 0 |
| 11 | 11,947 | 11,848 | 99 | 0 |
| total | **28,679** | **28,359** | **320** | **0** |

Thus every canonical terminal row in the finite leaf has a MAF witness with an
empty saturated set.  In particular, the NoMAF hypothesis is incompatible with
every enumerated terminal row even before considering split colorings.

## Why this matters

Previous split-coloring experiments already suggested that all rows violate
NoMAF, but they involved labeling/extension semantics and sometimes nonempty
residual saturated sets.  The present construction is semantically direct:

- `c3` is just a proper coloring of the large-block intersection graph;
- `N_c` is a pair-edge matching outside the support of color `c`;
- the residual degree bound is strict, so the hereditary forest/1-degeneracy
  condition is vacuous;
- peeled-core restriction then preserves MAF by the general restriction lemma
  already audited upstream.

This removes all ambiguity about peeled pair edges: even if the peeled core `M`
loses pair edges, restriction of these full-completion matchings remains valid.

## Unified structural target

The scan supports the following much stronger mathematical lemma.

### Strong absorption lemma (conjectural structural target)

Let `L` be one of the reduced finite-leaf configurations.  Suppose its large
blocks admit a proper `k`-coloring `c3` of their intersection graph, with
`k∈{6,7}` in the observed range.  Then there exist edge-disjoint pair matchings
`N_c` such that:

1. every edge of `N_c` is disjoint from every large block of color `c`;
2. after deleting `⋃ N_c`, every vertex has uncovered pair degree at most
   `12-k`.

If proved in the appropriate generality, this lemma would close the finite leaf
without terminal enumeration.  Even a version covering only triple-only depth11
and one-quad depth10 would cover almost all rows.

## Replication/color correlation: why the lemma is plausible

For triple-only configurations, a vertex in `r` large triples has initial
uncovered pair degree `12-2r`.  It is forbidden in at most `r` large-block
colors, so it has at least `k-r` colors available.  High-demand vertices are
therefore exactly the vertices with many available colors.  Conversely, a color
whose support is large consumes many replication incidences and therefore
removes demand.  This negative correlation is the central structural mechanism.

For `k=6` the strict target is residual degree at most6.  In the triple-only
case the hit demand is roughly:

```text
r=0 -> 6 hits
r=1 -> 4 hits
r=2 -> 2 hits
r>=3 -> 0 hits
```

The numbers are smaller if the vertex lies in special cores with already-covered
center/petal structure.  Yet total demand is still substantial, so this is not a
trivial greedy Hall argument.  It is a genuine dense partial list-edge-coloring
phenomenon.

## Core13 confirmation

For the dominant core13 subclass (six petal triples plus five transversal
triples), the scan was especially clean:

```text
dominant rows:             4,613
large-block 6-colorable:   4,611
strict residual <=6:       4,611/4611
remaining two rows:        proper 7-coloring + strict residual <=5 witness
```

Thus core13 is not a hard obstruction for MAF; it is actually a model case of
the general absorption phenomenon.

## Certificate implications

Even without a full structural proof, these witnesses are much smaller and
semantically cleaner than full round-robin colorings:

- only a proper coloring of 10-11 large blocks is needed;
- typically about 20-26 pair edges are colored;
- no information is needed for the remaining pair edges;
- the forest condition requires no certificate at all because the saturated set
  is empty.

A proof-oriented stream can store, per row: the large-block color assignment
and the `(edge,color)` list.  This is probably smaller than explicit full
completion colorings and avoids Hindman extension/labeling machinery entirely.

## Caveats

1. These are CP-SAT witnesses, not yet kernel-checkable streams.  They need an
   exact exporter and independent verifier.
2. The scan covers canonical terminal rows; it is not a replacement for
   enumeration completeness.
3. The proper `k`-coloring used is the minimum coloring found by backtracking.
   Any proper `k` coloring is acceptable; minimality is not mathematically
   necessary.
4. The result does not yet prove the strong absorption lemma.  It identifies a
   much sharper and more plausible lemma than the earlier fixed round-robin or
   split-labeling routes.


## Proof-oriented witness stream prototype

The scan has now been converted into an exact binary witness stream plus an
independent decoder/verifier.

Files in this handoff:

- `strong_maf_witnesses_sma2.bin` — compact witness stream, **468,684 bytes** raw;
- `export_strong_maf_witnesses.py` — CP-SAT exporter/prototype generator;
- `repack_verify_strong_sma2.py` — SMA1→SMA2 repacker and independent verifier.

Verifier result:

```text
rows 28679 count 28679 bad 0
bitpos 3749403 totalbits 3749408 trailing 5
edges 298773
```

The verifier independently checks, for every row:

1. large-block colors form a proper intersection coloring;
2. every stored pair edge is an uncovered completion pair;
3. every pair edge avoids the support of all large blocks of its color;
4. each color class is a matching;
5. no pair edge repeats across colors;
6. final uncovered degree is at most `12-k`, hence the saturated set is empty.

SMA2 format is uncompressed and proof-oriented:

```text
header: bytes "SMA2" + uint32le row count
per row, LSB-first bitstream:
  kcode: 1 bit       (0 means k=6, 1 means k=7)
  colors: depth*3 bits
  edge_count: 5 bits
  per edge: residual_edge_index 6 bits + color 3 bits
```

Residual edges are ordered lexicographically among pairs not covered by any
large block.  The format depends on the canonical row list/order as input; it
is not a self-contained enumeration proof.  zstd-19 size is only a compression
benchmark, not a kernel encoding: **441,727 bytes**.


## Metadata binding and independent cross-verification

Pinned hashes:

```text
SMA2 witness sha256:
9d3939fbd130665e534a2144a21fa6be19a9c50e00cbd339fb3f1942f698485d

concatenated row list sha256:
6e47c5a8a5e40e99b8abe18bcf768ad1dd7edf7151c111c701e5d6181e0d42f3
```

`strong_maf_sma2_metadata.json` records the row order, decimal-mask convention,
bit order, witness hash and row-list hash.  R1 also wrote a second independent
verifier with matching output:

```text
rows28679 count28679 bad0 edges298773
bitpos3749403 trailing5
k6=28359 k7=320
```

Important interpretation caveat confirmed by row6311: the existential witness
includes a choice of proper large-block coloring.  A different first/DSATUR
coloring can make absorption infeasible.  Therefore the structural lemma must
state **there exists a proper coloring together with absorbing matchings**, not
that every proper coloring works.


## Equitable strengthening

A further scan shows that the coloring can simultaneously be chosen equitable:
every large-block color class has at most two blocks.  Exact result:

```text
equitable proper coloring exists:      28679/28679
strict absorption using that coloring: 28679/28679
k=6: 28359 rows; k=7: 320 rows; failures: 0
```

Thus the structural target can be strengthened without losing any row:

```text
There exist a proper k-coloring of the large-block intersection graph with
color classes of size at most two, and color-avoiding pair matchings lowering
every residual degree to at most 12-k.
```

This is important because every color support is small.  In the triple-only
case a color class contains either one or two disjoint triples, so its support
has size at most six.  The crude upstream capacity theorem is still too weak,
but the outside-support pair graph is dense enough that a specialized matching
or list-edge-coloring theorem is plausible.

A useful demand/availability table for triple-only k=6 rows is:

```text
replication r   initial residual degree   strict hits needed   forbidden colors   slack
0               12                       6                    0                  0
1               10                       4                    1                  1
2                8                       2                    2                  2
>=3             <=6                      0                    >=3                large
```

Most rows have no replication-zero vertex; then maximum hit demand is only4.
Replication-zero vertices occur in support-12 rows, but they have all six
colors available.  Hence high demand is correlated with high color
availability.  This tradeoff is the main reason a structural proof may exist.

Current proof-oriented reformulation:

1. choose an equitable large-block coloring;
2. choose a small subgraph `H` of the residual pair graph with degree at least
   the hit demand at every vertex;
3. edge-color `H` so that edge `uv` receives a color forbidden neither at `u`
   nor at `v`.

The second and third steps are coupled, but extra hits are harmless.  This
slack may allow `H` to be chosen in a structurally simple way rather than as a
minimum b-matching.
