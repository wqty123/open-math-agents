# Packed Scan Witness Streams v2, parent-key cap32768

Date: 2026-12-13

This is the preferred machine input for Lean proof generation. Compared with compact v1 it bit-packs the two large streams (parent row masks and permutation witness ids), while retaining enough metadata for independent audit.

## Validation and sizes

```text
shards 388
positive parents 534186
scan events 12664768
parent line-mask entries 5206622
decode mismatches in producer roundtrip: 0
independent structural parse errors: 0
witness index bounds errors: 0
row ordering errors: 0
raw bytes total 41128052
bytes/shard mean 106000.1 p50 71369 p90 151699 p99 193751 max 202298
archive sha256 a7f82a979863c76869112a4a1af2cd5e387e4062c5aa9f9457e398a16ab9595a
```

Lean-relevant packed payload estimate, excluding audit-only scan state ids and using hex text at four source characters per byte equivalent:

```text
mean about 187300 source bytes/shard
p99 about 327009
maximum about 336810 (shard32)
```

This leaves roughly 175KiB below the 512KiB production cap for decoders, checker calls, theorem glue, and separators.

## Format

Every `shardN.swb2` has a 96-byte little-endian header:

```text
0..11   magic E19SCWIT0002
12..15  u32 version = 2
16..19  u32 shard id
20..23  u32 positive parent count
24..27  u32 permutation dictionary count
28..31  u32 scan event count
32..35  u32 witness bitwidth
36..39  u32 total parent line count
40..47  u64 permutation section offset (=96)
48..55  u64 parent metadata section offset
56..63  u64 row bitstream offset
64..71  u64 witness bitstream offset
72..79  u64 total file size
remaining bytes zero
```

Sections:

1. Permutation section: `permutation count` u64 words in canonical scan 4-bit-nibble encoding. Bits `[4i,4i+3]` are the output position of input vertex `i`. Index 0 is identity. Convert to Lean `E19Atomic.pos` 5-bit encoding by repacking each nibble into bits `[5i,5i+4]`; the identity then is `0xc5a928398a418820`.
2. Parent metadata: one fixed 8-byte record per positive parent:
   `u32 scan state id; u8 line count k; u8 zero; u16 event count`.
   Scan state ids are audit metadata only; Lean proof payload need not serialize them.
3. Row bitstream: exactly `sum(k)` unsigned 13-bit values, in parent metadata order and ascending row-mask order within each parent. Bit order is LSB-first within both values and bytes: value bit 0 goes to the next byte bit 0..7 stream position.
4. Witness bitstream: exactly `sum(event count)` unsigned witness-bitwidth values, in parent metadata order and ascending numeric insertion-candidate order within each parent. Each value is a permutation dictionary index.

No alignment padding is used inside the bitstreams. The witness order contract is essential: raw scan-generation order grouped by insertion size is *not* valid for Lean `candList`.

## Producer

`pack_scan_witness_v2.cpp` converts and validates the semantically checked compact v1 streams produced by `build_compact_scan_witness32.cpp`. Canonical child equality for every one of the 12,664,768 events was already validated before witness-only compression (`badchild 0`, `badperm 0`).
