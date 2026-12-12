# Packed Scan Internal Witness Streams v3, parent-key cap32768

Date: 2026-12-13

**Corrective format.** v1/v2 stored one permutation witness per canonical scan edge and are not compatible with `SIUnionRowsStepInterface.checkNodeScanStream2`: terminal cost22/23 quickScan branches are locally validated and consume no witness. v3 stores witnesses only for internal edges with `costL parent + candidateCost ≤ 21`. Do not use v1/v2 witness order.

## Counts and validation

Our independent canonical-edge recount is:

```text
internal witnesses cost≤21: 2455025
  type0 1147085, type1 214716, type2 1093224
terminal edges cost22/23: 10209743
total canonical scan edges: 12664768
```

Kernel independently counted `2455050 / 10209718`, a 25-edge boundary difference still under cross-check; type0 internal count agrees exactly. The format issue is independent of that small discrepancy.

Builder validation over every canonical edge, including terminal edges:

```text
derived child rows == canonical child scan rows: 12664768 / 12664768
badchild 0
badperm 0
packed decode mismatch 0
independent packed structural errors 0
positive parents parsed 534186
internal witnesses parsed 2455025
```

## Sharding and ordering

- Same parent-key cap32768 shard boundaries as prior scan artifacts: 388 shards.
- Parent records cover **all 534,186 positive parents**, including 455,088 parents whose quickScan edges are all terminal and therefore have `internal witness count = 0`.
- Parent order: ascending scan state id.
- Witness order within parent: ascending numeric insertion candidate mask, matching Lean `candList`.
- Terminal edge order is implicit in candidate computation, not witness storage.

## Sizes

```text
raw bytes total 18449748
bytes/shard mean 47550.9 p50 52218 p90 65377 p99 100815 max 138475
internal witnesses/shard mean 6327 p50 4533 p90 16298 max 32765
positive parents/shard mean 1376.8 max 5298
permutation dictionary entries total 295189
permutation dictionary entries/shard mean 761 p99 2214 max 10527
archive sha256 ed0cb7e0187c338b728917a97a8588feb3a02c9056dacf63bc343ad283200d6b
```

Estimated direct Lean literal payload before metadata packing:

```text
shard0  about303206 chars (permutation-dictionary dominated)
shard33 about264845 chars
shard32 about243554 chars
```

These estimates use hex limbs/lists and include decimal parent count lists; packing parent metadata and permutation dictionaries into bitstreams should reduce them further.

## Binary format

Each `shardN.swb3` has a 96-byte little-endian header:

```text
0..11   magic E19SCWITP003
12..15  u32 version = 3
16..19  u32 shard id
20..23  u32 positive parent count
24..27  u32 permutation dictionary count
28..31  u32 internal witness count
32..35  u32 witness bitwidth
36..39  u32 total parent line count
40..47  u64 permutation section offset (=96)
48..55  u64 parent metadata section offset
56..63  u64 row bitstream offset
64..71  u64 witness bitstream offset
72..79  u64 total file size
remaining bytes zero
```

Sections are the same as packed v2 except witness count means internal witnesses only:

1. Permutation dictionary as u64 canonical scan 4-bit-nibble words; index0 identity.
2. Fixed 8-byte parent metadata: `u32 scan state id; u8 line count k; u8 zero; u16 internal witness count`.
3. Row bitstream: 13-bit canonical sorted row masks.
4. Witness bitstream: witness-bitwidth permutation dictionary indices for internal quickScan edges only.

Scan state ids are audit metadata, not required in Lean payload. Child ids/types are omitted because the checker derives child rows by insertion+permutation; terminal edges are omitted because the checker validates cost22/23 insertions locally and consumes no witness.

## Producers

- `build_compact_scan_witness32_internal.cpp`: semantic child validation and internal-only compact v3 streams
- `pack_scan_witness_v3.cpp`: bit-packed v3 streams
- `audit_internal_edge_counts.cpp`: independent cost/type count program
