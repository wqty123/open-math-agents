# Compressed coloring declaration-level DCE audit (2026-12-13)

Status: exact local compile measurement on a textually spliced hybrid of kernel's uncompressed
WL3 shard626 proof library, kernel's compressed plane data module, and kernel's greedy semantic
glue. This is not yet an OMA production file and not a fused scan+coloring proof.

## Measurements

The hybrid compressed coloring leaf before declaration pruning:

- size: **330,220 bytes**
- direct Lean compile: rc0, **9.75 s / 7.48 GB**

After constant-closure declaration pruning rooted at `shardCatalog_properColoring`:

- size: **277,409 bytes**
- declarations retained: 196 of 339
- direct Lean compile: rc0, **8.41 s / 7.36 GB**

Kernel's compressed plane module is 183,766 bytes, split exactly as:

| component | bytes |
|---|---:|
| `rawBigPlanes` | 166,041 |
| `permDigitPlanesCompressed` | 15,902 |
| `full` literal mask | 1,558 |
| width/checker glue | about 250 |

Thus the compressed coloring leaf's non-plane-data proof/library residue after DCE is about
**93.6 KiB**. The compression and DCE measurements therefore compose as expected.

## Scan/coloring fixed-footprint intersection

Compared against the accepted declaration-pruned bucket31 scan endpoint:

- scan toy proof: 139,373 bytes, real `tools/check.sh` accepted;
- compressed coloring proof: 277,409 bytes, direct compile;
- common declaration names: 39;
- exactly text-identical normalized declarations: 36;
- exact-common declaration source bytes: about **11.9 KiB**.

A naive union estimate is therefore:

```text
139,373 + 277,409 - 11,892 ≈ 404,890 bytes
```

This is below the 512 KiB production cap by about 107 KiB before any deeper refactoring of
shared permutation/bitplane infrastructure. It is only a constant/textual union estimate, not
yet a fused proof file.

## Decisive next compression step

`rawBigPlanes` alone is 166,041 bytes of the compressed coloring leaf. Kernel's parent mapping
measurement makes parent/template plus insertion-candidate reconstruction plausible, and the
type0 definitional scan edge is the natural catalog-row axis. If canonical coloring row planes
are derived from scan evidence rather than serialized independently, the current fixed union
could drop toward roughly **239 KiB plus scan evidence and glue**:

```text
404,890 - 166,041 ≈ 238,849 bytes
```

This does not solve the separate type1/type2 scan-completeness axes, but it makes clear that
independently serialized catalog row planes should be eliminated before narrower widths or
more aggressive generic compression are considered.

## Files

- `WL3Shard626CompressedHybrid.lean`: exact hybrid before pruning.
- `WL3Shard626CompressedHybrid.pruned.lean`: exact pruned compile-passing hybrid.
