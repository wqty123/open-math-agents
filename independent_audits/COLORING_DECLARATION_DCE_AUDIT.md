# Coloring declaration-level DCE audit (2026-12-13)

Status: prototype measurement on kernel's uncompressed experimental WL3 shard626 coloring leaf;
not a production proof and not a replacement for kernel's compressed plane module.

## Result

The same declaration-level dependency pruning prototype used for bucket31 was applied to
`WL3Shard626.lean`, rooted at `shardCatalog_properColoring`.

- original leaf: **458,125 bytes**
- pruned leaf: **405,163 bytes**
- declarations retained: 184 of 330
- direct Lean compile of the pruned standalone leaf: rc0, about **7.31 s / 7.16 GB** (versus kernel's approximately 9.74 s / 7.32 GB for the unpruned leaf)

The byte reduction is only 11.6% because uncompressed literal plane data dominates this leaf.
Using kernel's stated stored-plane payload of about 315,622 bytes, the residual non-payload
source/proof-library footprint after DCE is approximately **90 KiB**, versus roughly 143 KiB
in the original whole-leaf estimate.

## Composition with kernel's plane compression

Kernel's compressed greedy/run plane module for the same width6144 shard is **183,766 bytes**.
If the residual coloring proof-library footprint remains near 90 KiB, the compressed coloring
leaf estimate becomes roughly **273 KiB plus glue**, rather than the earlier approximately
458 KiB uncompressed or 327 KiB compressed-before-DCE estimate.

This is only an estimate: compressed run decoding adds proof-library declarations, and the
exact union must be measured on kernel's `CycRawPlane6144Compressed.lean` artifact.

## Fused-leaf implication

The scan-side bucket31 toy proof after the same DCE method is **139,373 bytes**, real
`tools/check.sh` accepted. A naive sum of compressed-coloring estimate and scan toy footprint
is about **412 KiB**, already below the 512 KiB cap before accounting for shared
encode/bitplane/permutation infrastructure. Therefore width4096–6144 fused leaves should no
longer be ruled out solely by fixed library size.

The remaining hard constraint is production scan payload and axis mismatch:

- scan lanes enumerate insertion/candidate evidence;
- coloring lanes enumerate catalog representatives;
- kernel's current scan-payload calibration gives mean about 57.5 KiB/shard but low-K shards
  up to 527–696 KiB before coloring under the experimental parent-WL partition.

Thus shard sizing must optimize scan-positive-edge cost and coloring-row cost jointly;
fixed library size is no longer the obviously dominant blocker.

## Files

- `WL3Shard626.pruned.lean`: pruned uncompressed coloring prototype.
- `prune_standalone_lean.py`: generalized standalone-file pruner prototype.
