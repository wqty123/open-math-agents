# Hybrid Minimum-Parent + Type0 Scan Evidence Format v3

Status: validated replacement for recursive-minimum v2 evidence selection.

Schema/packing is identical to `MINPARENT_EVIDENCE_FORMAT_V2.md`; only edge selection semantics differ.

## Selection rule

For each terminal seed row assigned to the shard, the first incoming edge is the minimum-parent edge
used for routing (`minp/mincand/mint/minperm`). After that first edge, all internal ancestors follow
the type0 definitional parent chain to the root. Consequently:

- terminal seed nodes may have type0/type1/type2 incoming evidence;
- non-seed internal nodes always have type0 incoming evidence;
- no recursive minimum-parent chain is required or encoded.

This matches restored endpoint v1.1: minimum-parent routing is needed only at the terminal/catalog
member boundary; internal coverage can use definitional scan ancestors.

## Validation

Implementation: `build_hybrid_shard_evidence_v3.cpp`, using canonical `sicm0001_edges_v1.bin` and rows
reconstructed exclusively from the type0 forest. Independent row reconstruction validation on shard0
returned zero parent/level errors and zero target-mask mismatches for both cap12288 and cap4096.

Validated aggregate results:

| manifest | shards | nodes mean/max | bytes mean/max | type2 mean/max |
|---|---:|---:|---:|---:|
| cap12288 | 585 | 14425.9 / 27476 | 395426 / 708200 | 855.8 / 5352 |
| cap4096 | 1764 | 4913.5 / 10605 | 134247 / 271000 | 283.8 / 1977 |

Comparison with recursive-minimum v2: node totals are nearly unchanged, but type2 permutation evidence
is roughly halved (cap12288 mean 1410 -> 856, worst shard202 10190 -> 5352).

# Erdos19 minimum-parent scan evidence format v2

Per-shard binary files `shard<N>.mpebin` encode the recursive minimum-parent scan closure of the shard's terminal rows. This is untrusted witness data for proof production; Lean must recompute and validate all mathematical properties.

Canonical input edge stream: `/tmp/e19scanprod/sicm0001_edges_v1.bin`, sha256 `e5fd384c5636faa187112bc82c7e85cb8937e080b612ef856ef577833c6a9c5f`.

## Validation invariants already machine-checked during generation

- scan state rows reconstructed solely from the type0 definitional-parent forest;
- all 7,157,240 terminal row masks match `/tmp/target_rows_sicm0001.bin` exactly (`rowmaskbad 0`);
- recomputed minimum-parent keys reproduce `/tmp/minparent_modpoly3_assignments.bin` exactly for every terminal row (`assignmentbad 0`);
- every terminal row's minimum-parent key lies in its assigned shard interval (`terminalMinParentKeyBad 0`).

## Header (96 bytes)

```text
0..11   ASCII magic "E19SHMPC0001"
12..15  u32 format_version = 1
16..19  u32 node_record_size = 24
20..23  u32 node_count
24..27  u32 target_count
28..31  u32 shard index
32..35  u32 terminal-row support tree (12 or 13)
36..39  zero
40..55  u128 little-endian shard lo key
56..71  u128 little-endian shard hi key
72..95  zero
```

## Node records

Exactly `node_count` records of 24 bytes, sorted by increasing global scan state id. Type0 parents always have smaller discovery ids. For recursive minimum-parent edges the parent also normally appears earlier in the closure vector after sorting, so parent slots are topological in practice for type0; proof production must not assume topological order for reference edges without checking it.

```text
0..3    u32 global scan state id
4..7    u32 selected minimum-parent scan state id (0 for root)
8..9    u16 insertion candidate mask
10      u8 level / line count
11      u8 flags: bits0..1 edge type (0 definitional, 1 identity reference, 2 permutation reference); bit2 globally terminal target
12..13  u16 parent slot in this file, or 65535 for root
14..15  zero
16..23  u64 canonical 4-bit-per-vertex permutation word; nibble x maps generated vertex x to output position
```

After node records: `target_count` u32 slots, in shard manifest ordinal order, pointing at terminal target nodes.

Row reconstruction semantics:

- type0: child rows are the sorted insertion of `candidate` into parent rows;
- type1/2: insert `candidate` into parent rows, apply the 4-bit permutation to every row mask, then sort;
- type1 uses the identity permutation `0xcba9876543210`; type2 carries a nonidentity permutation.

Sample shard0 cap4096 was independently parsed and checked: file size/counts exact, parent links topological, zero row reconstruction errors, and all target masks bit-for-bit exact.

## Measured batches

### independent greedy cap4096 manifest

```text
shards1764
closure nodes mean4901.48 p50 4467 p90 6059 p99 7253 max10369
binary bytes mean133961 p50 123380 p90 161804 p99 190544 max265336
distinct type2 edges mean504.31 p90 1169 p99 1427 max3879
```

### coloring cap12288 manifest

```text
shards585
closure nodes mean14396.00 p50 13208 p90 17367 p99 19819 max26633
binary bytes mean394540 p50 365676 p90 466024 p99 524900 max687968
distinct type2 edges mean1409.65 p90 3340 p99 4110 max10190
```

### cap4096 nested inside cap12288 coloring shards

```text
shards2197 (maximum 4 scan subshards per coloring shard)
closure nodes mean3938.81 p50 4379 p90 5926 p99 7081 max10445
binary bytes mean107658 p50 121480 p90 158572 p99 186412 max267160
```
