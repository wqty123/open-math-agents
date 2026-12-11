# DVLC0004 weighted chunk-interleaved lanes

Status: kernel-oriented chunk-interleaved reencoding of `DVLM0004`. The information content is exactly the same; only byte/plane ordering changes so every 4096-lane chunk is contiguous and independently embeddable.

## Result

- raw size: `43,483,736` bytes
- raw sha256: `878f4196165ab95da0fdd85102cefddb950c1608d02c754052536dfad0e7162d`
- inverse transform reconstructs `DVLM0004` exactly, sha256 `ede2920aa1a7ed927e958da3f153e357b687d7814888f4f27fbca148407e9ea9`

## Layout

Header is the same 88-byte header as `DVLM0004`, except magic is ASCII `DVLC0004`. All widths remain multiples of 4096 lanes:

```
edge chunks          3,093 chunks of 4,096 edge lanes
reference chunks     1,321 chunks of 4,096 reference lanes
permutation chunks     930 chunks of 4,096 nonidentity-reference lanes
```

Payload order:

1. for each edge chunk, the two edge-type planes, each 512 bytes;
2. for each reference chunk, the 23 child-index planes, each 512 bytes;
3. for each permutation-reference chunk, the 52 permutation-bit planes, each 512 bytes.

Thus every chunk is contiguous:

```
edge chunk size          2*512  = 1,024 bytes
reference chunk size    23*512  = 11,776 bytes
permutation chunk size  52*512  = 26,624 bytes
```

Within each 512-byte plane, bit order is unchanged: lane ordinal `q` within the chunk is bit `q % 8` of byte `q / 8`, equivalently Nat `testBit q` in little-endian binary interpretation. Global lane ordinal is `4096*chunk_index+q`.

## Use with batch index

`dvwm0004_batch_index.csv` supplies exact starts/counts in all relevant lane index spaces:

- scan lanes: `scan_start/active`;
- edge type chunks: `edge_start/accepted`;
- definition ordinals: `def_start/defs`;
- reference child lanes: `ref_start/refs`;
- permutation lanes: `perm_start/perms`.

This avoids deriving these cumulative offsets during kernel replay. The semantic content remains exactly the validated `DVWM0004` transition stream.
