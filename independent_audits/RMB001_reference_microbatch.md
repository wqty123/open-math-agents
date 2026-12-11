# RMB001 reference-permutation microbatch

Status: kernel test data for bit-sliced reference-edge permutation checking. It contains the first 4,096 nonidentity-reference (`type2`) edges at parent level 10 in candidate-major `DVCM0006` scan order. Level 10 is representative of the dominant high-level reference workload.

## Artifact

- binary `/tmp/rmb001_qscm_type2_first4096.bin`
- size `327,744` bytes
- sha256 `8414dd430010c668969285a14ff2ee1b14c8659a584cf9cad5dbcd74e7121978`
- independent recheck: all 4,096 rows satisfy exact permutation transport (`VALID rmb rows 4096 exact`).
- moved-point histogram in this batch: 1,572 transpositions, 580 4-moved, 557 6-moved, 446 8-moved, 356 10-moved, 258 12-moved, 120 fully moved, and small counts in other classes.

## Exact type2 level distribution in DVCM0006

```
parent level  type2 references
0             2,285
1             3,193
2             5,171
3             9,632
4             23,187
5             53,432
6             134,747
7             307,648
8             319,747
9             829,809
10            189,004
total         1,877,855
```

## Byte format

All integers little endian. Header is 64 bytes:

| offset | type | meaning |
|---:|---|---|
| 0 | 8 bytes | ASCII `RMB001  ` (two trailing spaces) |
| 8 | u32 | lane count `4096` |
| 12 | u32 | actual record count `4096` |
| 16 | u32 | zero/reserved |
| 20 | u32 | vertex count `13` |
| 24 | u32 | maximum line slots `11` |
| 28 | u32 | record stride `80` |
| 32 | 32 bytes | zero padding |

Each 80-byte record:

| offset | type | meaning |
|---:|---|---|
| 0 | u32 | parent stream state index |
| 4 | u32 | referenced child stream state index |
| 8 | u8 | parent level |
| 9 | u8 | child line count `parent level+1` |
| 10 | u16 | inserted candidate mask |
| 12 | u32 | zero |
| 16 | u64 | reference permutation, 4 bits per vertex |
| 24 | u16[11] | sorted unpermuted inserted child line masks, zero-padded |
| 48 | u16[11] | expected referenced child representative masks, zero-padded |
| 70 | 10 bytes | zero padding |

Validation semantics: apply the 4-bit permutation to every endpoint of every unpermuted inserted child line mask, sort the resulting line masks numerically, and compare exactly with the expected child representative masks.

## Bitplane-friendly validation note

Sorting the mapped lines is not mathematically necessary. Since the permutation is valid and therefore preserves distinctness, it is enough to check set membership: every mapped input line must equal at least one expected child line. For a bit-sliced implementation,

```
mapped[i][y] = OR_x (bit(cm[i],x) AND [perm[x] = y])
hit[i] = OR_j eq16(mapped[i], child[j])
valid = AND_i hit[i]
```

where `i,j` range over the child line count and zero-padded slots are masked inactive. This avoids an 11-element sorting network at the cost of at most 121 sixteen-bit equality tests per lane, and inactive slots can be forced valid. For mixed batches, an active-lane mask is again required.
