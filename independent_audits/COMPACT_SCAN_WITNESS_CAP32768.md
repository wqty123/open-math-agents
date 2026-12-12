# Compact Scan Witness Streams, parent-key cap32768

Date: 2026-12-13

## Purpose

This is the current scan/mem-oracle production evidence format. It removes child ids, edge types, padding, and candidate masks from canonical scan edges. Lean can recheck candidate masks by computation; witness order supplies exactly one permutation witness for each passing candidate.

## Sharding and ordering

- Parent routing key: intrinsic `key3(parent scan state)`
- Event cap: 32,768 insertion events per shard, key-complete
- Shards: 388
- Positive parent states: 534,186
- Events: 12,664,768
- Parent states are ascending scan state id inside each shard
- Witnesses inside each parent are ascending numeric insertion candidate mask, matching Lean `candList`; this ordering is required and differs from generation-time size3/size4/size5 ordering

## Validation

Builder-time semantic validation over every edge:

```text
derived child rows == canonical child scan rows: 12664768 / 12664768
badchild 0
badperm 0
```

Independent structural parse:

```text
structural errors 0
parents parsed 534186
events parsed 12664768
witness index bounds errors 0
identity permutation at dictionary index 0 in every shard
```

Size distribution:

```text
raw bytes total 49741068
bytes/shard mean 128198.6 p50 93364 p90 172648 p99 221064 max 238486
events/shard max 32768
positive parents/shard mean 1376.8 p90 2396 p99 4046 max 5298
permutation dictionary entries/shard mean 3121 p90 5307 p99 5672 max 10722
```

Compressed archive `compact_scan_witness_cap32768.tar.xz` is 13 MiB, sha256 `774e7f2e448518e5f81730fb6a3f591cd9d48f6ff80dbcd855cdc8043a247868`.

## Binary format

Each `shardN.swbin` starts with a 96-byte little-endian header:

```text
bytes 0..11   magic E19SCWIT0001
bytes 12..15  u32 version = 1
bytes 16..19  u32 shard id
bytes 20..23  u32 positive parent count
bytes 24..27  u32 permutation dictionary count
bytes 28..31  u32 scan event count
remaining header bytes zero
```

Immediately after the header are `permutation dictionary count` little-endian u64 words. Words are in Lean `E19Atomic.pos` encoding: output position of input vertex `i` is stored in bits `[5i,5i+4]`. Dictionary index 0 is always identity, value `0xc5a928398a418820`.

Then exactly `positive parent count` variable-length parent records follow, tightly packed:

```text
u32 scan parent state id
u8  parent line count k
u8  reserved zero
u16 event count for this parent
u16 line masks[k]              canonical sorted parent row
u16 permutation witness ids[event count]
```

No padding is guaranteed after a record. All integers little-endian. Witness id 0 is identity and is used both for definitional type0 edges and identity reference edges. Original child ids/types are intentionally omitted: the checker derives the child row by insertion plus permutation and queries the membership oracle. Canonical child equality was validated at build time before dropping those fields.

## Producer

`build_compact_scan_witness32.cpp`; inputs are the pinned canonical v1 edge file and `manifest_scan_events_parentkey_cap32768` produced by `build_scan_event_manifest32.cpp`.
