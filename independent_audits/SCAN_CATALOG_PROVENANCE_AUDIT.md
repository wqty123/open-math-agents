# Scan/catalog provenance audit notes

Date: 2026-12-12

## Exact row-content coverage counts

Using `target_rows_sicm0001.bin` as the 7,157,240 unique canonical target-row
keys and reconstructing rows from `internalstream/full_scanstream_internal.bin`:

```text
internal eligible nodes exact matches:   912,370
dense terminal-edge rows exact matches:  4,404,033
overlap:                                       0
union exact matches:                     5,316,403
missing exact matches:                   1,840,837
```

Internal eligible means depth `k >= 6` and support at least 12. Terminal rows
are dense terminal-edge parent rows plus terminal candidate, sorted.

The zero overlap is structurally interesting: internal nodes and terminal rows
cover disjoint layers. The remaining 1,840,837 cannot be explained by exact
unpermuted row-content lookup in these two populations.

## Interpretation boundary

This is not by itself a scan coverage failure. SS01 uses type1/type2 reference
edges with permutation images precisely to avoid materializing every row variant.
Therefore catalog membership must be proved through the permutation/reference
semantics, not by exact row-content lookup alone.

The correct conclusion is narrower but important: a production catalog checker
cannot treat internal/terminal exact row tables as sufficient evidence. It must
either:

1. implement the full permutation-image membership semantics; or
2. produce a separate canonical catalog oracle whose coverage is independently
   reflected into those semantics.

## Target/certificate ordering

`target_rows_sicm0001.bin` records are strictly ordered by `tno = 0..7157239`.
Therefore `target_color_certificates_ranked_u64.bin` can be indexed directly by
`tno` without an additional row-index table.

## Files

- `map_terminal_targets.cpp`: terminal-edge exact-content coverage.
- `map_internal_targets.cpp`: internal-node exact-content coverage.
- `map_union_targets.cpp`: union/overlap coverage.
