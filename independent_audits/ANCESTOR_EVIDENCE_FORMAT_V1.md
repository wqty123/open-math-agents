# Erdos19 ancestor evidence format v1

Per-shard binary files `shard<N>.ancbin` encode the type0 definitional-parent ancestor closure of the shard's terminal rows. This is untrusted witness data for proof production; Lean must recompute and validate all mathematical properties.

## Header (96 bytes)

```text
0..11   ASCII magic "E19SHANC0001"
12..15  u32 format_version = 1
16..19  u32 node_record_size = 16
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

Exactly `node_count` records of 16 bytes, sorted by increasing global scan state id. Since type0 parents always have smaller discovery ids, this is topological order.

```text
0..3    u32 global scan state id
4..7    u32 type0 parent state id (0 for root)
8..9    u16 insertion candidate mask
10      u8 level / line count
11      u8 is terminal target in this shard
12..13  u16 parent slot in this file, or 65535 for root
14..15  zero
```

After node records: `target_count` u32 slots, in the shard manifest ordinal order, pointing to the node entries representing the terminal rows.

Rows are not duplicated: the row masks of a non-root node are exactly the sorted insertion of `candidate` into its parent node's rows. The root is the empty row family.

## cap4096 production batch

```text
shards 1764
nodes mean5838.40 p50 4834 p90 8237 p99 8944 max12744
bytes mean109740 max220384 total193581360
```

Sample shard0 of cap6144 was independently parsed and checked: node count/target count/file size exact, parent links topological, all target row masks bit-for-bit equal to `/tmp/target_rows_sicm0001.bin`, zero errors.
