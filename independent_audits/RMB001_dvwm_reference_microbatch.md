# RMB001 weighted-stream reference microbatch

Purpose: real reference-permutation test data for kernel bitplane prototypes, aligned to the weighted primary-only candidate-major stream `DVWM0004`. This is test data, not a certificate format.

## File

- `/tmp/rmb001_dvwm_type2_first4096.bin`
- size `327,744` bytes
- sha256 `9480ed1234ba3e2bb9a45c30a2dcdd0b664230a7b31615cfe10d4f23df35e1ce`
- source: first 4,096 type-2 nonidentity reference edges whose parent level is 10 in `DVWM0004` scan order

The byte layout is exactly `RMB001` as previously frozen: 64-byte header, then 80-byte records containing parent state index, referenced child state index, parent level, child line count, inserted candidate mask, packed permutation, sorted unpermuted inserted-child masks, and expected referenced-child representative masks.

Extraction replayed the full weighted stream and revalidated every reference permutation. Result:

```
VALID states 7256376 edges 12666227 types 7256375,1604216,3805636 scanstates 1147086 candidates 398250710 legal 85550529
```

Weighted type-2 references by parent level:

```
0:2285 1:3193 2:5171 3:9906 4:24742 5:59911
6:170069 7:381211 8:384575 9:1149146 10:1615427
```

Total nonidentity references: 3,805,636.
