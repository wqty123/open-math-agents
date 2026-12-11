# WSBB001 weighted-primary scan microbatch

Purpose: real reference data for kernel bit-sliced fixed-candidate scan prototypes under the recommended weighted primary-only mainline. This is test data, not a certificate format.

## File

- `/tmp/wsbb001_dvwm_l10_s3_c145_first4096.bin`
- size `294,976` bytes
- sha256 `e7ddf3d69687aee3efc3293e2332ce8b7a59ae0246cad73065545d8d8abe5e23`
- source: first 4,096 cost-active level-10 parent states in candidate-major `DVWM0004` state-index order
- fixed candidate: size 3, mask `145 = {0,4,7}`

Decision distribution:

```
0 illegal candidate:      3134 lanes
1 primary-filter reject:   497 lanes
2 qsec-filter reject:        0 lanes (unused in weighted mode)
3 accept:                  465 lanes
```

The byte layout is the same 64-byte header plus fixed 72-byte records as `QSBB001`, except magic is ASCII `WSBB001 `. Codegree and qsec payload fields are retained for layout compatibility but are not semantically used by the weighted scan; both qsec u16 fields are zero in this artifact.

## Exact weighted decision algorithm

For fixed `(level L, size s, candidate mask M)` and each cost-active parent lane:

1. Legality: every parent line `u` must satisfy `popcount(u & M) ≤ 1`, and `parent_cost + cost(s) ≤ 23`.
2. Let `D=Σ_{x∈M}d(x)` using parent endpoint degrees. Candidate primary is `D+6s`.
3. Let `hit` mean that some parent line with parent primary equal to the parent maximum `MS` intersects `M`. Child maximum existing primary is exactly `MS+1` when `hit`, otherwise `MS`.
4. If candidate primary is below that maximum, decision is 1; otherwise decision is 3. Equality accepts. Decision 2 is never used.

## Stream cross-check

`check_wsbb001_stream.cpp` independently replays `DVWM0004`, tracks this exact fixed-candidate level-10 batch, and compares acceptance positions with decision-3 lanes. Result:

```
mbactive 482568 streamaccepts 465 mismatches 0
VALID states 7256376 edges 12666227 types 7256375,1604216,3805636 scanstates 1147086 candidates 398250710 legal 85550529
```
