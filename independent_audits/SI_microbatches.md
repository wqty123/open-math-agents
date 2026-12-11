# SI reference and terminal microbatches

These microbatches are aligned to the candidate-major `SICM0001` stream and are intended for kernel bitplane prototypes.

## RMB001 SI reference microbatch

File: `rmb001_sicm_type2_first4096.bin`

```text
size       327,744 bytes = 64 + 4096*80
sha256     cec5fe3eada59da08654f87be25a2fac6460a36c5a5d63d1624a63735d95f685
```

It contains the first 4,096 level-10 nonidentity permutation reference edges in `SICM0001` order.  The layout is the same 80-byte record format as `RMB001_dvwm_reference_microbatch.md`: parent/child state indices, level, candidate mask, packed permutation, sorted unpermuted child masks, and expected representative masks.

The generating replay independently validated the full stream after the SI scan-domain correction:

```text
VALID states 7256376 edges 12664768 types 7256375,1603266,3805127
candidates 231703329 legal 45108155
```

Nonidentity type-2 references by parent level:

```text
0:2285 1:3193 2:5171 3:9906 4:24742 5:59911
6:170069 7:381184 8:384484 9:1148755 10:1615427
```

## CTMB001 SI cyclic terminal microbatches

Files:

```text
ctmb001_sicm_k6_first4096.bin
sha256 13dd9631b9696f8bd6945ddc3fed0a5866cc16afda1ab223286f28d285907fe7

ctmb001_sicm_k11_first4096.bin
sha256 efbc8bfcbd0cbbdba7e5162d2cec0e2c71d6f7b86150097a8431e3a7a8b4226b
```

Both use the existing `CTMB001 ` 64-byte header plus 4096 fixed 64-byte records.  The K6 batch starts at terminal ordinal zero; the K11 batch starts at ordinal `4,442,677`.  The packed permutation/color payload comes directly from the fully validated `d13mp002_sicm_cyclic.bin` certificate (`7157240/7157240` valid rows), so the microbatch payloads inherit that independent validation.

The K6 hash exactly equals the corresponding weighted-stream microbatch.  This is expected cross-validation: the earliest low-level first-discovery rows coincide across the two maximal-invariant filters.  K11 differs because high-level discovery representatives depend on stream order.
