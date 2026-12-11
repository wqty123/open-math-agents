# QSBB001 qsig scan microbatch

Purpose: real reference data for kernel bit-sliced fixed-candidate scan prototypes. This is test data, not a certificate format.

## File

- `/tmp/qsbb001_l10_s3_c145_first4096.bin`
- size `294,976` bytes
- sha256 `34e9791d58d52d538d1e6494d0b5d9b4d3a3ec643a4d6b46c23137c7c6ad5147`
- source: first 4,096 cost-active level-10 parent states in candidate-major `DVCM0006` state-index order
- fixed candidate: size 3, mask `145 = {0,4,7}`

Decision distribution in this batch:

```
0 illegal candidate:       2526 lanes
1 primary-filter reject:    882 lanes
2 qsec-filter reject:        87 lanes
3 accept:                   601 lanes
```

This batch was chosen because it exercises all four control-flow outcomes, unlike the lexicographically first mask 7 which is illegal in all first 4,096 lanes.

## Byte layout

All integers little endian. Header is 64 bytes:

| offset | type | value |
|---:|---|---|
| 0 | 8 bytes | ASCII `QSBB001 ` (trailing space) |
| 8 | u32 | lanes `4096` |
| 12 | u32 | parent level `10` |
| 16 | u32 | candidate size `3` |
| 20 | u32 | candidate mask `145` |
| 24 | u32 | actual record count `4096` |
| 28 | 36 bytes | zero padding |

Then fixed 72-byte records:

| offset | type | meaning |
|---:|---|---|
| 0 | u32 | parent state index |
| 4 | u8 | parent cost |
| 5 | u8 | expected decision 0/1/2/3 as above |
| 6 | u8 | parent maximum primary `MS` |
| 7 | u8 | hit flag: candidate intersects a parent primary-max line |
| 8 | u16[10] | parent line masks in representative order |
| 28 | u8[13] | vertex degrees |
| 41 | u8[13] | vertex codegrees |
| 54 | u8[10] | parent line primary keys |
| 64 | u8 | candidate endpoint degree sum `D` for legal lanes |
| 65 | u8 | candidate new primary for legal lanes |
| 66 | u8 | child maximum existing primary for legal lanes |
| 67 | u8 | zero |
| 68 | u16 | candidate new qsec when primary-tied, else zero |
| 70 | u16 | maximum existing tied-line qsec when primary-tied, else zero |

The parent states themselves were reconstructed from the independently validated `DVCM0006` stream. Decision semantics are exactly the qsig parent-side incremental arithmetic in `QSIGIncremental.lean` and the scan order in `DVCM0006`. As a stream-level cross-check, the 601 decision-3 lane positions exactly match the 601 accepted edge positions emitted by the real `DVCM0006` scan for this candidate batch.

## Exact fixed-candidate lane algorithm

For fixed `(level L, size s, candidate mask M)` and each active parent lane:

1. Legality: every parent line `u` must satisfy `popcount(u & M) ≤ 1`, and `parent_cost + cost(s) ≤ 23`.
2. Updated endpoint degree is `d'(x)=d(x)+1` for `x∈M`, otherwise `d(x)`. Let `D=Σ_{x∈M}d(x)` using parent degrees.
3. Candidate primary is `D+6s` (`D+s` updated endpoint degree sum, plus weight `5s`).
4. Because the candidate is legal, every existing line intersects it in at most one vertex. Let `hit` mean that some parent line with parent primary equal to the parent maximum `MS` intersects `M`. The maximum existing-line primary in the child is exactly `MS+1` when `hit`, otherwise `MS`.
5. If candidate primary is below that maximum, reject. If strictly above, accept with no qsec work.
6. If equal, compute updated codegrees. For `x∈M`, `cc'(x)=cc(x)+D-d(x)+s-1`. For `x∉M`, `cc'(x)=cc(x)+aa(x)`, where `aa(x)` is the number of candidate endpoints paired with `x` by existing parent lines (equivalently, the number of intersecting parent lines containing `x`; linearity prevents duplicates).
7. Candidate qsec is `Σ_{x∈M}cc'(x)^2`. For every existing line whose updated primary equals the maximum, compute `Σ_{x∈u}cc'(x)^2` and take the maximum. Reject exactly when candidate qsec is strictly smaller; equality is accepted because the candidate still attains the lexicographic maximum.

This is the exact semantics used both by `DVCM0006` edge emission and by the QSBB expected decisions.
