# D13MP002 strict-cyclic terminal certificate for qsig dense rows

Status: preferred terminal certificate candidate. This v2 input-order oracle supersedes the valid but more complex v1 tie-sorted oracle; v2 removes the per-row sort while preserving full coverage. It replaces generic greedy terminal replay for the qsig dense branch because every target row is covered by the existing strict cyclic/modular terminal semantics (`ov` empty).

## Exact artifacts

- certificate `/tmp/d13mp002_qsig_cyclic.bin`
- raw size `7,175,118` bytes
- raw sha256 `d0d7fb495f78f120a7a35286cd305c5b3a6386cc85c2f7c5310da9340e0c3e66`
- xz size about `4.5 MB`
- xz sha256 `6bcd1636bd5d141b39fb2e490bf99fd6e99b70a5000c33e98c55dbb6ebe7d7c5`
- independent validator `/tmp/validate_d13mp002.cpp`
- validation result: `VALID rows 7157240 valid 7157240 greedyfail 0`

Alignment: rows are exactly the 7,157,240 dense target rows extracted from parent-major `DVFC0006` in `/tmp/target_rows_qs0006.bin`. If candidate-major `DVCM0006` becomes the kernel execution stream, target rows and this certificate must be re-extracted/regenerated in that state order.


## Target-row byte format and ordinal mapping

Both `/tmp/target_rows_qs0006.bin` and `/tmp/target_rows_qscm0006.bin` use the same variable-length row format with no global header. Rows are emitted during exact stream replay only when a **definition edge** first creates a child state satisfying `6≤k≤11` and support at least 12. Therefore terminal ordinal `t` is zero-based, dense rows are in first-discovery stream order, and the certificate row at ordinal `t` corresponds exactly to target row `t`.

Each row is:

| type | meaning |
|---|---|
| u32 | stream state index of the dense child |
| u32 | terminal ordinal `t`, increasing consecutively from 0 |
| u8 | line count `k` |
| u8 | zero padding byte |
| `k`×u16 | the state's line masks in the exact first-discovery representative order used by the stream |

The line-mask array is the representative's internal sorted numeric order as reconstructed by stream replay. Target-row files contain no trailing bytes. Parent-major `/tmp/target_rows_qs0006.bin` has size `217,762,204` and sha256 `63fa58e671619464db785ac33aa4472a2845a8e76149c8d8a7ebfa32f48f8d10`; candidate-major `/tmp/target_rows_qscm0006.bin` has size `217,762,204` and sha256 `39cd4e6b3e32f674a77fab10ac72ddf8e44c0950a494135554d5cb3e029234ec`.

## Permutation table

The certificate contains 1,264 fixed vertex permutations. Source byte table before packing:

- `/tmp/d13g1264_perms.bin`
- size `16,432` bytes (13 one-byte entries per permutation)
- sha256 `468238b3634d6763fba5550eadfa5c7c595ea1f226765e9881f925153abc881f`

Provenance: the first 64 and next 200 permutations are the already-used random terminal-search tables `/tmp/d13g64_perms.pkl` and `/tmp/d13g_extra200_perms.pkl`; the final 1,000 were generated with Python `random.seed(20261212)` by rejection sampling duplicate permutations. The exact table is frozen inside the certificate, so these generation details are audit provenance only, not mathematical input.

In `D13MP002`, each table entry is repacked as one little-endian unsigned 64-bit integer

```
w = sum_{x=0}^{12} perm[x] << (5*x)
```

This is exactly the 5-bit-lane encoding expected by `E19Atomic.pos`/`termRowOK`. Since valid entries are `<13`, bit 64 is never set.

## Byte-level format

All integers little endian.

| offset | type | meaning |
|---:|---|---|
| 0 | 8 bytes | ASCII `D13MP002` |
| 8 | u32 | row count `7,157,240` |
| 12 | u32 | permutation count `1,264` |
| 16 | `8*nperms` bytes | packed permutation table as above |
| then | variable | one escape-coded permutation index per row |

Entry coding:

- index `<255`: one byte equal to the index;
- index `>=255`: byte `ff`, then u16 index.

There is no packed-color payload and no fallback row. End-of-file must occur exactly after the last row entry.

## Deterministic color-assignment oracle

For each row, let `blocks` be its sorted numeric big-line masks in target-row order and let `w` be the table permutation selected by the row index. Relabel each block by `w` using the existing `applyMaskPos` semantics, preserving block order.

For a color `c` and vertex `x`, define the cyclic partner

```
z = (c + 13 - x) mod 13.
```

Color `c` is initially allowed for block `u` iff for every `x in u`, either `z=x` or the pair `{x,z}` is covered by some relabeled big block. Equivalently, the uncovered completion pair `{x,z}` does not exist.

Let `avail[u]` be this 13-bit allowed-color mask. Process blocks in original input block order. At each step choose the least color in `avail[u]` not already assigned to an intersecting earlier block. If no color is available the row is rejected. The resulting assignment is packed as 5 bits per block in original input block order, exactly as `packed` in `termRowOK`.

This oracle is deterministic and involves no backtracking. The independent validator `/tmp/validate_d13mp002.cpp` recomputes it from raw qsig target rows and the certificate permutation indices; it does not reuse generator assignment output.

## Exact validation performed

The independent validator rereads `/tmp/target_rows_qs0006.bin`, decodes every certificate entry, validates the selected permutation, recomputes the deterministic assignment above, and checks the strict cyclic certificate conditions:

1. intersecting big lines receive distinct colors;
2. for every big line of color `c` and every incident vertex `x`, the cyclic partner pair `(x,z)` is not an uncovered completion pair;
3. row count and end-of-stream alignment are exact.

Result: all `7,157,240` rows valid, zero greedy failures.

## Lean semantic bridge

The checked object is precisely the strict form already handled by existing compiled components:

- `E19AtomicMask.termRowOK` with empty override list;
- `E19AtomicMask.termRow_sound` / `termRow_sound_oracle`;
- `E19PackedTerminal.terminalCertificateColoring_of_colored`.

Thus no new terminal-coloring mathematical theorem is needed. The kernel obligation is efficient reflection of the deterministic oracle and `modCertOK` arithmetic over the row stream.

## Composition-level batching note

True-terminal compositions are concentrated in a very small set (notably pure-triple K11 and high-cost mixed K10). This certificate already removes the generic greedy bottleneck, but composition-aware batching may further reduce kernel cost by specializing the allowed-color/greedy oracle for the few composition lanes.

## Candidate-major aligned variant

A parallel certificate aligned to the candidate-major enumeration stream `DVCM0006` has also been generated and independently validated:

- rows source `/tmp/target_rows_qscm0006.bin`, raw sha256 `39cd4e6b3e32f674a77fab10ac72ddf8e44c0950a494135554d5cb3e029234ec`
- certificate `/tmp/d13mp002_qscm_cyclic.bin`
- raw size `7,175,216` bytes
- raw sha256 `9b100c468303667e0b5a9985eb712cafc77a797a5d2a89c3729b0ad458a2478d`
- xz size about `4.8 MB`; sha256 `b7a6792beb9b748014fb85f8fe8422770bf37ef250e89afdeba88f34d6202d94`
- independent validator result `VALID rows 7157240 valid 7157240 greedyfail 0`

The candidate-major variant cannot be obtained by merely permuting the parent-major certificate, because first-discovery representatives are labeled differently. It was regenerated directly on the candidate-major rows with the same 1,264 permutations and the same input-order deterministic oracle.

In both parent-major and candidate-major extraction, target-row ordinal ranges by cardinality are contiguous:

```
K6 0..6764        6,765 rows
K7 6765..53424    46,660 rows
K8 53425..300476  247,052 rows
K9 300477..831393 530,917 rows
K10 831394..4442676 3,611,283 rows
K11 4442677..7157239 2,714,563 rows
```

Exact-composition contiguous runs are much fewer in candidate-major order (`14,399`) than parent-major order (`125,325`), another reason candidate-major is preferable for batched terminal reflection.


## Fast equivalent availability computation (exactly validated)

The nested color/pair scan in the semantic oracle can be reduced to small bitmask arithmetic. For each relabeled vertex `x`, define a 13-bit safe-color mask `safe[x]`. Bit `c` is set exactly when the cyclic partner `z=(c-x) mod 13` is either `x` itself or a vertex already paired with `x` by a big block. Since `c=(x+z) mod 13`, this mask is constructed by initializing bit `(2x) mod 13` and, for every big-block endpoint pair `{x,y}`, setting bit `(x+y) mod 13` in both `safe[x]` and `safe[y]`. The available-color mask of a block is then simply the bitwise AND of `safe[x]` over its endpoints. The input-order first-fit greedy stage is unchanged.

This is not an approximation: `/tmp/check_cyclic_fastavail.cpp` recomputed all candidate-major rows with this optimized availability computation and reproduced the exact packed assignment of every one of the 7,157,240 rows (`VALID fastavail rows 7157240 exact 7157240`). It eliminates the inner scan over all big blocks inside the color loop and is the recommended kernel implementation structure.

## Lean executable oracle specification

`CyclicTerminalOracle.lean` is a compilable scalar Lean specification of the original input-order oracle. `CyclicTerminalOracleFast.lean` is the recommended optimized executable specification: it compiles with only `[propext, Classical.choice, Quot.sound]` and reproduces the exact packed assignments of the first 12 real candidate-major rows in a kernel smoke test. It defines `cyclicOracle` and proves `cyclicOracle_sound` with only `[propext, Classical.choice, Quot.sound]`. A smoke test concatenating this file with the first 12 real qsig rows verified by kernel `rfl` that the Lean oracle reproduces the exact C++ packed assignments and that `termRowOK` accepts them. This file is the semantic reference for any bitpacked or batched implementation.

## Fixed-stride kernel-friendly variant (`D13MP003`)

`D13MP003` is an optional implementation variant with identical mathematical content and oracle, but every row index is stored as a fixed little-endian `u16`; the escape coding is removed. This doubles raw size but makes row indexing fixed-stride and easier to transpose/bit-slice in kernel code.

Parent-major alignment:

- raw size `14,324,608`; sha256 `08bc533fe14a8e57700975918d4baaf8944ae3e2c3adc1bc37ca3e1735adccb7`
- xz size about `4.8 MB`; sha256 `10814dcaf62a62255df1d56a652c1230dc0243a393131adead85d30b25b7dbcc`
- validation `VALID rows 7157240 valid 7157240 greedyfail 0`

Candidate-major alignment:

- raw size `14,324,608`; sha256 `588d8cc78befbdb56f6b9b7bae11e6db968f42529a968ca5912621dff4565694`
- xz size about `5.1 MB`; sha256 `64efacecb40e5e717fdddff2dd539dfc1d8ba73e61ecc3b82aac4f4d8e3eea5b`
- validation `VALID rows 7157240 valid 7157240 greedyfail 0`

Byte format: same header and permutation table as `D13MP002` except magic `D13MP003`; then exactly one unsigned little-endian `u16` permutation index per row, with no escape rule and no trailing bytes.
