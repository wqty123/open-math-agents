# D13GQSIG0006: terminal coloring certificate aligned to DVFC0006 representatives

Status: full external terminal certificate generated directly on the first-discovery labeled
representatives reconstructed from `DVFC0006`, then independently replay-validated.  This corrects
the labeling mismatch in the earlier catalog-representative reindexing experiment.

## Exact result

```
terminal rows       7,157,240
valid rows          7,157,240
greedy rows         7,157,236
explicit fallbacks  4
validator: rows 7157240 valid 7157240 invalid 0 fallback_valid 4
```

Target rows are exactly the DVFC0006 stream states with `6≤k≤11` and support at least 12, ordered
by increasing stream position.  The extraction also confirmed exactly 7,157,240 rows.

## Files

- `d13g64_perms.bin`: same 64 permutation table as the earlier D13G prototypes.  Slot 63 is reserved as fallback in
  this terminal format; it happened never to be needed as a first-success greedy code.
- `d13g64_qs0006_codes6.bin`: 6-bit little-endian terminal codes, 5,367,930 bytes.
  Codes 0..62 select permutations; code 63 is fallback.
- `d13g64_qs0006_fallback.bin`: `u32 count=4`, then per row `u32 stream_state_index`,
  `u32 terminal_ordinal`, `u8 nblocks`, and one color byte per deterministic block.
- `validate_d13g64_qs0006.cpp`: independent full validator.

Hashes:

```
codes6    be4331260f705ba83be24a1a9bdad53517e0629de7b2757b5b156af3598ee56e
fallback  4b9f407d767ab8ec8a971cdbde7b88e884bd0604db78d8c3cfbde9996802c598
```

## Replay semantics

Greedy replay is unchanged:

1. apply the selected vertex permutation;
2. sort relabeled big masks increasingly as integers;
3. append uncovered pair masks increasingly as integers;
4. first-fit the least available color in `0..12`.

Fallback block order is unpermuted big masks sorted increasingly, followed by uncovered pair masks
sorted increasingly.  Validation requires all incident block colors at every vertex to be distinct.

## Fallback rows

```
stream index  terminal ordinal  k   masks
8250          4729              6   [7,56,193,776,1041,2305]
8253          4730              6   [7,56,193,776,1041,2058]
10503         6643              6   [7,56,73,146,448,3584]
63439         53403             7   [7,56,448,585,1170,2340,3584]
```

All four explicit colorings were independently produced by CP-SAT and rechecked by the validator.

## Important labeling note

Unlike the earlier the earlier D13G prototypes/DVFEC reindexing artifacts, these codes were generated on the exact
labeled representatives that DVFC0006 reconstructs.  No catalog↔stream isomorphism transport is
needed.  This is the terminal certificate that should be aligned with DVFC0006/qsig.
