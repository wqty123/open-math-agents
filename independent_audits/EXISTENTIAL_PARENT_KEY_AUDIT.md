# Existential maximal-deletion parent keys (2026-12-13)

Status: full-scale audit of SICM0001 scan stream/target rows; not a production proof artifact.

## Exact scan/maximal-deletion alignment

For every one of the **7,157,240** terminal target rows, the set of modular round-2 keys of
incoming scan parents (type0 definitional edge plus type1 reference/orbit edges) is exactly the
set of modular round-2 keys obtained by deleting each mathematically `MaximalSI` line:

```text
rows 7157240 parentKeyExact 7157240 bad 0 badmiss 0 badextra 0
```

Thus the scan stream already contains exactly the evidence axis needed for an intrinsic
existential parent-key predicate. No deterministic type0 parent or canonical deletion rule is
required. This avoids the orientation-dependence obstruction of hybrid type0 keys.

## Intrinsic coverage predicate

The proposed shard predicate is essentially:

```lean
∃ x, MaximalSI G x ∧ lo ≤ key (G.erase x) ∧ key (G.erase x) < hi
```

This predicate is permutation invariant without choosing a unique parent: relabeling only
reindexes the existential/maximality witness. Union completeness follows because every nonempty
family has at least one `MaximalSI` line, and adjacent parent-key intervals cover all parent keys.
Overlap between shards is sound; catalogs may overlap.

## Measured multiplicity and shard cost

Distinct parent-key multiplicity per terminal row:

```text
mean 1.4591, max 10
1:5,430,587  2:868,176  3:435,196  4:237,036  5:118,244
6:49,477     7:14,357   8:3,650    9:474      10:43
```

There are 163,034 distinct parent modpoly-round2 keys. Counting distinct terminal-child incidences
per parent key:

```text
mean 64.055, p50 16, p90 125, p99 752, max 30,770
```

Contiguous whole-key interval shards, before any mitigation for oversized keys:

| cap | shards | oversize keys | copy mean | total row copies |
|---:|---:|---:|---:|---:|
| 2048 | 5273 | 400 | 1.45841 | 10,438,182 |
| 4096 | 2691 | 117 | 1.45757 | 10,432,212 |
| 6144 | 1792 | 54 | 1.45675 | 10,426,325 |
| 8192 | 1344 | 30 | 1.45595 | 10,420,618 |

Here copy mean is the number of distinct shards in which a terminal row must be covered because
it has multiple maximal-deletion parent keys. By construction the type0/definitional parent of a
row belongs to exactly one parent-key shard, so the scan-tree fanout problem is removed rather than
merely reduced.

## Interpretation

This is not the hybrid type0 key that kernel correctly rejected. It is an existential invariant
predicate over all maximal deletion parents. The cost is roughly 1.46x terminal-row/catalog
duplication plus larger shard count; the benefit is exact alignment with scan type1 reference-edge
semantics and no ancestor-chain fanout. Oversize parent-key buckets are currently the main blocker
and motivate round3/round4 or otherwise sharper parent invariants.
