# Closure-cost-aware cap4096 sharding

This directory contains a corrected support-segmented closure-cost-aware shard layout.
It replaces row-count-only greedy cap4096 cuts while keeping the same key-sorted
`ordinals_u32.bin` order and the same modpoly round-3 routing key.

## Validation

The generated manifest at `/tmp/e19scanprod/manifest_closure6000` was rebuilt through
`build_hybrid_shard_evidence_v3` with all semantic data gates passing:

```text
rowmaskbad 0
assignmentbad 0
terminalMinParentKeyBad 0
shards 1785
sumnodes 8677587
recursiveMinParentClosureNodes mean 4861.39 p50 4484 p90 5984 p99 6000 max 6000
distinctType0Edges mean 4272.31 max 5991
distinctType1Edges mean 307.59 max 1173
distinctType2Edges mean 280.49 max 1194
```

Comparison with row-count-only cap4096:

```text
row-count-only: shards1764 nodes mean4913.5/max10605 type2 max1977 essential max56812
closure6000:    shards1785 nodes mean4861.4/max6000  type2 max1194 essential max33296
```

Here `essential = 4*nodes + 8*type2` bytes, the lower-bound measure used in
`FUSED_LEAF_CLOSURE_SIZE_AUDIT.md`. Thus the worst scan-metadata Lean literal projection
falls from about 142KiB to about 83KiB. Under the audit's fused-leaf model, the worst
cap4096 leaf estimate becomes roughly:

```text
83KiB scan metadata + 169KiB pessimistic non-row coloring + 133KiB semantic closure
  ≈ 385KiB
```

or about 307KiB if non-row coloring scales to the row-count-adjusted 91KiB estimate.
This makes route-B fused cap4096 compatible even with a 420KiB gate under the
pessimistic coloring assumption, before any further metadata compression.

## Method

Rows remain in the existing key-sorted ordinal order. Greedy cutting is performed
separately inside the support-12 prefix (`[0,1123151)`) and support-13 suffix. For each
key group (never split), the exact marginal number of newly covered recursive-minparent
closure nodes is computed against the current shard's closure set. A shard is closed
before the group if adding it would exceed either 6000 closure nodes or 4096 rows.
The first key range in each support segment is forced to `lo=0`; each segment ends at
the existing top key sentinel `4058283696216101355520`.

`shards.jsonl.xz` is the full manifest. `closure6000_cuts_segmented.tsv.xz` is the
compact cut/node-count table. `emit_closure6000_segmented.cpp` is the measurement and
cut-generation prototype; it is an audit artifact, not a production Lean generator.
