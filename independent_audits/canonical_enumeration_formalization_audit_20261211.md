# Formalization audit: exact-five canonical enumeration completeness

Date: 2026-12-11.  Scope: what is and is not certified by `gen_biglines_fix.cpp` and the canonical row census.

## Engineering completeness argument

The corrected enumerator has a sound monotonic-search shape:

- pair disjointness inside large blocks is exactly the linear-space intersection condition;
- cost contributions are positive, so every prefix of a cost-≤23 final row also satisfies the cost bound;
- every prefix of a 5-colorable final row is 5-colorable;
- support pruning is only an optimistic upper bound, so it cannot remove a completable row;
- every final row can be reached by adding its blocks one at a time in some order, and every prefix of that chain survives the same monotone filters.

Thus, assuming correct canonical deduplication and implementation, the terminal census should not omit any exact-five isomorphism class.  The exact canonical row-vector agreement between independent serializations is strong engineering evidence.

This is not yet a Lean certificate: nauty canonicalization, thread-local/global deduplication, and the search tree itself are trusted external computation.

## Arithmetic and partition consistency

The originally reported total `2,371,455` was an arithmetic typo.  The depth counts sum to `2,371,480`, matching the local line counts exactly.

The support-aware counts partition the same census exactly:

- support13: `1,841,429`
- support12: `530,051`
- total: `2,371,480`

This is a useful consistency check, but support12 scan completion must not be confused with census input counts.

## Exact chromaticity is not the soundness-critical part

For the coloring endpoint, extra rows are harmless: if a superset of all possible counterexample rows is certified colorable, the target rows are colorable.  Therefore kernel reflection does not need expensive certificates that rows are not 4-colorable.

For enumeration completeness, the relevant monotone filter is 5-colorability, not exact chromatic number.  Every prefix of an exact-five final row is 5-colorable.  Four-colorable intermediate states can occur on the way to an exact-five final row, so they cannot be pruned from the completeness search merely for being 4-colorable.

A consequence: terminal exact-five output alone is insufficient to reconstruct the enumerator's completeness proof.  The intermediate canonical states, or an equivalent extension-closure/decision-tree certificate, are required.

## Block-size multiset compression

Cost tightly constrains block-size multisets.  For depths 6–11 the possibilities are small; in particular:

- depth11: necessarily eleven triples;
- depth10: either ten triples or nine triples plus one 4-block;
- depth9: either nine triples or eight triples plus one 4-block;
- depth8: no 5-block except the `(7 triples, one 5-block)` case; otherwise only triples plus at most two 4-blocks in the lower depths.

This is a strong structural compression hook that should be exploited in any decision-tree or reflective enumeration certificate.


Measured support13 type distributions sharpen this hook:

| depth | dominant block-size types (counts) |
|---|---|
| 6 | mixed small cases; only 57 rows total |
| 7 | `(4 triples,3 quads)`: 1232 of 1809 |
| 8 | `(6 triples,2 quads)`: 11272 of 15919 |
| 9 | `(8 triples,1 quad)`: 43286; all-triples: 3276 |
| 10 | `(9 triples,1 quad)`: 798285; all-triples: 62908 |
| 11 | all-triples: 915889 |

Thus the dominant high-depth enumeration lane is not generic size-3–5 hypergraph systems: it is almost entirely triple systems with at most one quad.  A decision tree or structural proof should split first by this much smaller type universe.

## Highpair r1/r2 scope caveat

Depth11 support13 rows have many large-repetition-one vertices: `886,934/915,889` rows have at least one rep1 vertex, while only `28,955` have none.  Across all support13 depths, only `35,214` rows have no rep1 vertex.

This does **not** mean the exact-five r2-only lane is only 35k rows.  `HasR1HighPairVertex` depends on the peeled-core edge set `S`, not just ambient large repetition.  A row can contain rep1 vertices while the high-S-degree witness vertices are all rep2; such mixed rows remain in the r2-only finite-certificate lane.  The exact-five census does not encode `S`, so rep1 statistics are only a compression hint and a warning that the all-row certificate stream is a conservative superset, not a usable exact scope reduction.

## Kernel-scale consequence

Even before no-omission certification, color-only kernel validation at the best current approximate cost (~12 ms/row) is hours of CPU for millions of rows.  Simple canonical prefix tries save only about26–28% of depth11 row-block scans.  A viable kernel artifact therefore needs one of:

1. a decision-tree enumeration certificate whose pruning structure compresses both completeness and per-row color validation;
2. a much faster reflective checker with a proved bitwise invariant;
3. structural theorems that eliminate large classes of rows rather than certifying each row independently.

## Most important missing artifact

The decisive missing object is not another independent rescan.  It is a compact, machine-checkable **extension-closure or decision-tree certificate** for the monotone search space, together with canonical-isomorphism witnesses.  Without that, the exact-five streams remain strong computational evidence but not proof certificates of completeness.
