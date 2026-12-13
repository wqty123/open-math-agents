# Xorshift16 closure6000 candidate manifest

Status: ready-to-review candidate production layout, contingent on approval of the xorshift16 routing key.
This is not a modpoly replacement in force yet.

Contents:

- `ordinals_u32.bin.xz`: 7,157,240 little-endian u32 terminal-row ordinals, concatenated as support-12
  key-sorted segment followed by support-13 key-sorted segment.
- `shards.jsonl.xz`: 1,783 closure-cost-aware cap4096/node6000 shard records.
- `emit_xorshift16_manifest.cpp`: exact generator.
- `SHA256SUMS`.

Validation performed after emission:

```text
JSON parse: 1783 records valid
ordinal payload size: 28,628,960 bytes = 7,157,240 * 4
sum row_count: 7,157,240
support-12 rows: 1,123,151
support-13 rows: 6,034,089
adjacent same-support hi/lo mismatches: 0
first support-12 lo: 0
first support-13 shard index: 284, lo: 0
final hi sentinel: 14,417,920 = 220 * 2^16
max row_count: 4096
max closure nodes: 6000
max type2: 1131
```

Emitter statistics agree exactly with the independently run distribution simulation:

```text
shards 1783
nodes mean4872.198542 p50 4494 p90 5972 p99 6000 max 6000
rows mean4014.155917 p50 4067 p90 4092 p99 4096 max 4096
type2 mean280.096467 p50 149 p90 827 p99 1034 max 1131
assigned key distinct 182137 meanbucket 39.2959 p50 30 p90 85 p99 168 max 1407
```

Important caveats:

- equal keys are never split by construction;
- key ordering and closure greedy use the exact xorshift16 round-4 candidate from
  `independent_audits/XORSHIFT16_ROUTING_KEY_AUDIT.md`;
- this validates layout/data consistency, not the Lean semantic correctness of the key or scan completeness;
- if the routing key is not approved, this manifest should be discarded rather than adapted piecemeal.
