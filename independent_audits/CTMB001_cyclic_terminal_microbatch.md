# CTMB001 cyclic terminal microbatch

Status: kernel test data for bit-sliced strict-cyclic terminal oracle prototypes. It is aligned to candidate-major `DVCM0006` rows and contains the first 4,096 terminal rows, all with line count `k=6`.

## Artifact

- binary `/tmp/ctmb001_qscm_first4096.bin`
- size `262,208` bytes
- sha256 `00566530772ad345de8455fd8825dc57454e0eab46be7ca05a66f9a9055f30fe`
- validation: optimized safe-mask oracle reproduces all 4,096 expected packed assignments exactly (`VALID ctmb rows 4096 exact 4096`).

## High-cardinality companion batch

A second artifact `/tmp/ctmb001_qscm_k11_first4096.bin` starts at terminal ordinal `4,442,677` and contains the first 4,096 candidate-major K11 rows. It uses the same format with header start ordinal `4,442,677`; size `262,208`, sha256 `64733bd16a845e22ccab607fb7f0386ea481b552858c81956808c3da8474cc46`, independently validated `4096/4096` exact. This is the more cost-representative terminal batch because every record has the maximum line count `k=11`.

## Byte format

All integers little endian. Header is 64 bytes:

| offset | type | meaning |
|---:|---|---|
| 0 | 8 bytes | ASCII `CTMB001 ` (trailing space) |
| 8 | u32 | lane count `4096` |
| 12 | u32 | actual record count `4096` |
| 16 | u32 | starting terminal ordinal `0` |
| 20 | u32 | vertex count `13` |
| 24 | u32 | maximum block slots `11` |
| 28 | u32 | record stride `64` |
| 32 | 32 bytes | zero padding |

Each 64-byte record:

| offset | type | meaning |
|---:|---|---|
| 0 | u32 | stream state index |
| 4 | u32 | terminal ordinal |
| 8 | u8 | line count `k` |
| 9 | u8 | zero |
| 10 | u16 | permutation table index |
| 12 | u32 | zero |
| 16 | u64 | packed permutation `w`, five bits per vertex |
| 24 | u64 | expected packed color assignment, five bits per original input block index |
| 32 | u16[11] | big-line masks in input order, zero-padded after `k` |
| 54 | 10 bytes | zero padding |

## Exact bitplane-friendly oracle equations

Let `u_i` be the permuted line mask in input order. All vertex/color indices are static, so no scattered array updates are needed.

1. Covered-pair adjacency:
   ```
   covered[x][z] = OR_i (bit(u_i,x) AND bit(u_i,z))
   ```
   for distinct static vertices `x,z`.
2. Safe colors:
   ```
   safe[x][c] = [c = (2x) mod 13] OR covered[x][(c+13-x) mod 13]
   ```
   (equivalently the second index is `(c-x) mod 13`, the cyclic partner `z`).
3. Block availability:
   ```
   avail[i][c] = AND_x (NOT bit(u_i,x) OR safe[x][c])
   ```
4. Input-order first-fit greedy: for increasing input block index `i`, choose the least color `c` with `avail[i][c]` and no intersecting earlier assigned block of color `c`.
5. Pack the resulting color in five bits at the original input block index `i`.

This is exactly the optimized scalar algorithm in `CyclicTerminalOracleFast.lean` and `check_cyclic_fastavail.cpp`; the latter reproduced every packed assignment in all 7,157,240 candidate-major terminal rows.

## Partial-batch warning

As with scan batches, partial terminal batches need an active-lane mask. Zero-padded records must not be interpreted as real rows.
