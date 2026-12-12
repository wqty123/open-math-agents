# Target-row cyclic certificate audit

Date: 2026-12-12

## Main result

All 7,157,240 canonical target rows in `target_rows_sicm0001.bin` have a cyclic
permutation + big-line-color certificate.

```text
target cyclic tested 7157240
found                 7157240
fail                  0
maxperm               962
meanperm              22.2858
generation time       66.24s
```

The generated certificate file was independently validated with direct modular
uncovered-pair checks:

```text
validated target rows 7157240 bad 0 reasons 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
```

`target_rows_sicm0001.bin` contains 7,157,240 records and exactly 7,157,240
unique row-content keys; there are no duplicate rows.

## Files

- `gen_target_cyclic.cpp`: generator; searches the 1264 D13MP002 cyclic
  permutation words and greedily assigns big-line colors under the modular rule.
- `validate_target_cyclic.cpp`: independent validator for the target-row file.
- `map_terminal_targets.cpp`: terminal-edge to target-row exact-content mapping audit.
- `valunified_fixed.cpp`: corrected validator for the older unified terminal-edge certificates.
- `test_cyclic1000_catalog.py`: sample-level proof that explicit active-pair colors
  are exactly round-robin sums under one of the 1264 permutations.

SHA256:

```text
0bc39a61f98819c0596ab62bb0813f6d551571c7792350f0a4e7ede125a82a18  target_cyclic_certificates.bin
35c7f3b60a083a76c35ff3325efc155c4d02d61cdb2ad14f25671d08f2b6d407  gen_target_cyclic.cpp
a073217d5491416d45dae8544ce55834480ffa8c87257a84d2e73baee81028c6  validate_target_cyclic.cpp
37716ff86d62371097a988e107f2a833b373f28efa12584b5259f400f8eea143  valunified_fixed.cpp
```

## Important validator bug found and fixed

The original `ValidateUnifiedTerminalCyclicCertificates.cpp` tested whether an
implicit pair was disjoint from every large row. That is weaker than the Lean
`fits` condition. Lean's `fits blocks pair` means no large row contains both pair
vertices; a pair intersecting large rows in at most one vertex is still an
implicit completion object and can cause a color conflict.

The corrected uncovered-pair test is:

```cpp
covered = exists big row bs with (bs & pair) == pair
```

After correction, the older terminal-edge certificates still validate:

```text
validated 10110033 bad 0 reasons 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
```

However, exact row-content matching shows those terminal-edge rows cover only
4,404,033 of the 7,157,240 target rows. That is not a coverage failure once
target-row certificates are generated directly, but it means the terminal-edge
certificate file alone is not the right production catalog artifact.

## Payload implications

Colors are in `0..12`, so each big-line color needs 4 bits. The permutation index
needs 11 bits because there are 1264 cyclic permutation words. A row has at most
11 big lines, hence worst-case certificate content is:

```text
11 bits permutation index + 11 * 4 bits big colors = 55 bits
```

Thus one row certificate fits in one `u64`. For 4096 rows this is about 28KiB of
binary information, or roughly 70-80KiB as hexadecimal Lean literals. The fixed
1264-word permutation catalog is about 8.2KiB binary / 23KiB hexadecimal source.

This is much smaller than explicit active packed colors, which average about
223 bits/row. The saving is possible because implicit-pair colors are derived as
round-robin sums `(p u + p v) mod 13` in the permuted frame.

## Soundness boundary

This audit establishes existence and machine validation of certificates. It does
not yet provide the Lean production reflection. In particular, production still
needs:

1. plane-native permutation lookup and row transformation;
2. plane-native modular addition for implicit-pair colors;
3. fixed/active slot expansion and zeroing of inactive or covered slots;
4. the technical-advisor hard canary requirements: no per-lane concrete `Finset`
   in kernel reduction paths, plane-wise membership checks, and chunked
   independent `decide` lemmas.

The certificates are witness data. The collision checker still has to validate
all plane-level object/color conflicts; the modular rule is not being assumed as
an unverified semantic theorem.

As an additional compatibility check, `check_targetcert_against_sample.py` maps
all 1000 rows of `CanonicalScale1000ChunkMatrix.lean` into the target catalog and
expands the compact certificates. The resulting big-line and implicit-pair colors
match the original explicit active packed union certificates nibble-for-nibble
in 1000/1000 rows. Thus the compact format is exactly the existing certificate
format, not a new competing coloring construction.
