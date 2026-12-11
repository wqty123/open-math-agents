# D13MP001 strict-cyclic terminal certificate for qsig dense rows

Status: preferred terminal certificate candidate. It replaces generic greedy terminal replay for the qsig dense branch because every target row is covered by the existing strict cyclic/modular terminal semantics (`ov` empty).

## Exact artifacts

- certificate `/tmp/d13mp001_qsig_cyclic.bin`
- raw size `7,167,520` bytes
- raw sha256 `585ab9b9594660a3609b6dd8e6dea51a8bda078ba5a8b861869ffba0fb67543a`
- xz size about `3.5 MB`
- xz sha256 `3eb06bf55b80049a158fb41c280f670dff98863aa3c7941819c532b3822f1188`
- independent validator `/tmp/validate_d13mp001.cpp`
- validation result: `VALID rows 7157240 valid 7157240 greedyfail 0`

Alignment: rows are exactly the 7,157,240 dense target rows extracted from parent-major `DVFC0006` in `/tmp/target_rows_qs0006.bin`. If candidate-major `DVCM0006` becomes the kernel execution stream, target rows and this certificate must be re-extracted/regenerated in that state order.

## Permutation table

The certificate contains 1,264 fixed vertex permutations. Source byte table before packing:

- `/tmp/d13g1264_perms.bin`
- size `16,432` bytes (13 one-byte entries per permutation)
- sha256 `468238b3634d6763fba5550eadfa5c7c595ea1f226765e9881f925153abc881f`

Provenance: the first 64 and next 200 permutations are the already-used random terminal-search tables `/tmp/d13g64_perms.pkl` and `/tmp/d13g_extra200_perms.pkl`; the final 1,000 were generated with Python `random.seed(20261212)` by rejection sampling duplicate permutations. The exact table is frozen inside the certificate, so these generation details are audit provenance only, not mathematical input.

In `D13MP001`, each table entry is repacked as one little-endian unsigned 64-bit integer

```
w = sum_{x=0}^{12} perm[x] << (5*x)
```

This is exactly the 5-bit-lane encoding expected by `E19Atomic.pos`/`termRowOK`. Since valid entries are `<13`, bit 64 is never set.

## Byte-level format

All integers little endian.

| offset | type | meaning |
|---:|---|---|
| 0 | 8 bytes | ASCII `D13MP001` |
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

Let `avail[u]` be this 13-bit allowed-color mask. Process blocks in increasing lexicographic order of

```
(popcount(avail[u]), input_block_index)
```

At each step choose the least color in `avail[u]` not already assigned to an intersecting processed block. If no color is available the row is rejected. The resulting assignment is packed as 5 bits per block in original input block order, exactly as `packed` in `termRowOK`.

This oracle is deterministic and involves no backtracking. The independent validator recomputes it from raw qsig target rows and the certificate permutation indices; it does not reuse generator assignment output.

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
