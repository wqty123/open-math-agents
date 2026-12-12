# Shard assignment data products (mother session, 2026-12-13)

Validated against cuts12288 with ERASED-minparent keys key(G.erase x):
- full 7,157,240 rows: zero outside, zero empty shards, max exactly 12288 (=cap), mean 12234
- C++ vs python erased-key implementations: 1500/1500 exact match

## erasedkeys.bin.xz (12.5MB xz; raw 143,144,800 bytes = 7,157,240 × 20B)

Per dense row in stream position order: `u32 stream_state_index` + `u128 erased_minparent_key` (little endian 16 bytes).

Witness selection rule: blocks with max card → among them max q (count of distinct intersecting other blocks) → among them min key(G.erase x). Matches endpoint M-predicate.

## rowshard.bin.xz (5.4MB xz; raw 42,943,440 bytes = 7,157,240 × 6B)

Per dense row in stream position order: `u32 ordinal` + `u16 shard_index` — the correct leaf assignment per cuts12288.

CRITICAL: erased keys are non-monotone in stream ordinal — leaf row assignment MUST use this table, never ordinal grouping. Measured: only 200/500 of the first ordinal rows land in shard0's key range.

## Catalog sizing (ancestor-closure measured with correct assignment)

Per-shard catalog states (rows + all definition ancestors): max 24,610, mean 16,670, ratio ~2.0× dense rows.
