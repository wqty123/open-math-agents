# Packed Scan Internal Nodes v4, parent-key cap16384

Date: 2026-12-13

This is the current production scanstream evidence format. It supersedes v1/v2/v3 for Lean generation.

## Semantic contract

- Scan nodes are only positive parents with at least one **internal** quickScan edge (`costL parent + candidateCost ≤ 21`).
- Terminal cost22/23 quickScan edges store no permutation witness and are not recursively represented as scanstream nodes.
- Explicit architectural assumption: terminal quickScan edge existence/legality is **not** proved parent-by-parent by scanstream evidence; it is carried by the dense coverage catalog and terminal row certificates.
- This filtering was approved by the scanmem/kernel line after measuring that 455,088 of 534,186 positive parents have zero internal witnesses.

## Aggregate data

```text
shards 151, key-complete by intrinsic key3(parent scan state)
scan nodes 79098
parent line-mask entries 692827
internal witnesses 2455025
terminal edges deferred to coverage/terminal certificates 10209743
maximum single-key internal witness group 2288
boundaries contiguous yes; first lo 0; final hi 4058283696216101355520
```

Validation:

```text
all canonical edges quickScan=true: 12664768 / 12664768
quickscan bad 0
internal cost≤21 count 2455025
derived child rows == canonical child rows for every internal edge: badchild 0
badperm 0
packed decode roundtrip bad 0
independent structural errors 0
parent state ordering errors 0
row ordering errors 0
zero-internal nodes in v4 files 0
```

## Size and production-width choice

cap16384 raw size:

```text
raw bytes total 7394646
bytes/shard mean 48971 p50 36482 p90 70610 p99 91724 max 103779
internal witnesses/shard mean 16258 max 16384
scan nodes/shard mean 523.8 p90 1091 p99 1461 max 2515
parent lines/shard mean 4588 p99 13149 max 22635
permutation entries/shard mean 1851 p99 3606 max 8159
```

Direct Lean literal payload estimate, before bitplane/rankmux optimizations:

```text
mean 97130 source chars/shard
p90 147448
p99 203104
max 222738 (shard0, permutation-dictionary dominated)
```

A cap32768 variant was measured but is not the recommended production width: 76 shards, direct literal payload max about349707 chars. cap16384 doubles fixed imports but leaves enough room for scanmem reflection machinery under the 512KiB cap.

Archive `packed_scan_internal_nodes_cap16384_v4.tar.xz` sha256 `641b0d18fa7ef047c2ef3d4fccc2512af53b1bf30db007da339865cc3dcaaed5` (2.9 MiB; excludes the reproducible high-entropy assignments blob).

## Important membership-oracle caveat

`v4 scan nodes` are expansion nodes, not a closed membership catalog. Exact audit of the 2,455,025 internal edges:

```text
internal-edge child is nonzero-internal scan node: 251002
internal-edge child is zero-internal:             2204023
of those, child is positive parent:               1325719
of those, child is nonpositive:                   1129306
```

Consequently the current v4 stream cannot instantiate `checkNodeScanStream2` with `mem` meaning “is one of the v4 scan-node row lists”. A production checker must either (a) be given a separate intermediate-row membership oracle/bitset, or (b) weaken/redefine `mem` so an internal edge proves only valid/scan-reachable derived rows rather than node membership. This is an open interface decision, not a binary corruption: all edge derivations themselves validate exactly.

## Binary format

Files are `shardN.swb4` with 96-byte little-endian header:

```text
0..11   magic E19SCWITP004
12..15  u32 version = 4
16..19  u32 shard id
20..23  u32 scan node count
24..27  u32 permutation dictionary count
28..31  u32 internal witness count
32..35  u32 witness bitwidth
36..39  u32 total parent line count
40..47  u64 permutation section offset (=96)
48..55  u64 node metadata section offset
56..63  u64 row bitstream offset
64..71  u64 witness bitstream offset
72..79  u64 total file size
remaining bytes zero
```

Sections:

1. Permutation dictionary: u64 Lean 5-bit `E19Atomic.pos` words. Index0 is identity `0xc5a928398a418820`. The producer has already repacked the canonical scan 4-bit-nibble words, so no conversion is needed in Lean.
2. Node metadata: fixed 8-byte records `u32 scan state id; u8 line count k; u8 zero; u16 internal witness count`. Scan state ids are audit metadata and need not enter Lean payload.
3. Row bitstream: 13-bit canonical sorted parent row masks, LSB-first bitstream.
4. Witness bitstream: witness-bitwidth permutation ids in ascending numeric insertion-candidate order within each node. This is exactly the order consumed by `candList`/`checkNodeScanStream2` after skipping terminal candidates.

`parent_states_sorted_u32.bin` lists the 79,098 scan nodes sorted by `(key3,state id)` for shard-boundary audit. `assignments_by_state.bin` is large/high-entropy and is not duplicated in git; it is reproducible from the producer.

## Producer/auditors

- `build_packed_scan_internal_v4_cap16.cpp`
- `build_packed_scan_internal_v4.cpp` (cap32768 variant)
- `audit_edge_quickscan.cpp`
- `audit_internal_edge_counts.cpp`
