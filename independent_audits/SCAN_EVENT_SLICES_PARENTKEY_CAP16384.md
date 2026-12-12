# Scan Event Slices by Parent Key, cap16384

Date: 2026-12-13

## Inputs and ordering

- Canonical edge input: `sicm0001_edges_v1.bin`, sha256 `e5fd384c5636faa187112bc82c7e85cb8937e080b612ef856ef577833c6a9c5f`
- Parent routing key: intrinsic `key3(parent scan state)`, not minimum-parent terminal routing
- Shard width: at most 16,384 scan insertion events per shard; key-complete (all parent states with equal key remain in one shard)
- Slice ordering inside every shard is frozen as `(scan parent state id, insertion candidate mask numeric)`, both ascending. Numeric candidate order is required because Lean `candList` enumerates mask values numerically, unlike generation-time size3/size4/size5 outer loops.

## Validated aggregate

```text
shards 776
scan insertion events 12664768
positive parent states 534186
events/shard min 15085 mean 16320.6 max 16384
maximum single-key event group 4206
raw slice bytes mean 391789 max 393312
bad parent ordering 0
bad strict candidate ordering 0
```

## File formats

`parent_states_sorted_u32.bin`: positive scan parent states sorted by ascending `(key3,state id)`, little-endian u32.

`assignments_by_state.bin`: one 20-byte record per scan state id:

```text
u32 shard id or 0xffffffff
u32 key3 high32
u32 zero padding
u64 key3 low64
```

Non-positive/non-parent states use sentinel shard `0xffffffff`. The large high-entropy assignment blob is not duplicated in git; it is reproducible byte-for-byte by `build_scan_event_manifest.cpp` from the pinned canonical edge input and key specification.

`edge_slices/shardN.evbin`:

```text
96-byte header
  bytes 0..11  magic E19SLEVT0001
  bytes 12..15 u32 version = 1
  bytes 16..19 u32 record size = 24
  bytes 20..23 u32 event count
  bytes 24..27 u32 shard id
  remaining header bytes zero
then exactly count canonical v1 edge records, layout unchanged:
  u32 parent scan state id
  u32 child scan state id
  u16 insertion candidate mask
  u8 edge type: 0 definitional, 1 reference identity, 2 reference permutation
  5 zero bytes
  u64 permutation nibble word
```

No scan catalog/edge bytes are trusted mathematically; they are proof-internal hints and must be recomputed/validated by Lean kernel checkers.

## Producer sources

- `build_scan_event_manifest.cpp`
- `slice_scan_events.cpp`
