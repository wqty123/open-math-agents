# DVLP0004 edge-to-scan-position lanes

Purpose: explicit alignment lanes connecting accepted edge ordinals to scan-lane positions. This is the missing input for the mux-tree/popcount alignment proof architecture.

## Source table

`gen_dvwm_edgepos.cpp` independently replays `DVWM0004` and writes `/tmp/dvwm0004_edgepos.bin`:

- magic `DVEP0004`
- `u32` edge count `12,666,227`
- `u32` position width `20`
- then one little-endian `u32` per accepted edge
- raw sha256 `5aa8bee702160e52198f5ed76954e82806c90db61955c8d2da07d4d082628a94`

The value for edge ordinal `q` is its zero-based cost-active scan-lane offset within its candidate batch. Independent audit:

```
maximum position       552,071  (< 2^20)
maximum chunk index          134  (position >> 12)
within-chunk maximum       4,095
monotonic/range errors          0
```

Positions are strictly increasing inside each candidate batch and are always below that batch's active scan-lane count. The low 12 bits are exactly the within-4096-scan-chunk position; the high 8 bits are the scan-chunk index within the candidate batch.

## Bitplane artifact

- `/tmp/dvlp0004_poslanes.bin`
- raw size `31,672,408` bytes
- raw sha256 `6eeeea1b43d7df9abfd977f4207959a333cab8e8faaf738ee90fa353d110834d`
- inverse lane extraction reproduced all `12,666,227` source positions exactly

Magic is `DVLP0004`. The 88-byte header stores edge count, width20, padded edge width `12,668,928`, split `12+8`, and zero padding. Payload consists of 3,093 edge-ordinal chunks. Each chunk contains 20 contiguous 512-byte bitplanes, so chunk size is `10,240` bytes. Plane `z` is bit `z` of the full local scan position. Padding lanes/bits are zero.

Use `dvwm0004_batch_index.csv` to map edge ordinals to candidate batches, or `dvwm0004_scanchunk_index.csv` to map scan chunks directly to edge ordinal ranges.

## Scan-chunk index

- `/tmp/dvwm0004_scanchunk_index.csv`
- sha256 `3a53d632f160532c12beadbe6e3bfc2a7ffab7a0811d5860ea499ada1fbaa236`
- rows `114,543` plus header
- totals: scan lanes `398,250,710`, accepted edges `12,666,227`

Columns:

```
gchunk,batch_row,lev,sz,cidx,mask,chunk_in_batch,scan_start,lanes,edge_start,edges
```

`lanes` is the real number of active scan lanes in the final partial chunk; full chunks have 4096. `edge_start/edges` is the exact contiguous edge-ordinal range whose positions lie in that scan chunk. This table is derived metadata for slicing/parallel compilation; semantic correctness still comes from replaying DVWM0004 plus validating the position lanes.
