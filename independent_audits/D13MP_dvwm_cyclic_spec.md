# D13MP002/003 cyclic terminal certificates aligned to DVWM0004

Status: full terminal certificate artifacts for the weighted-primary candidate-major stream `DVWM0004`. They use the first-discovery representatives extracted from that stream; qsig terminal rows were not reused.

## Alignment input

- target rows: `/tmp/target_rows_dvwm0004.bin`
- rows: `7,157,240`
- target-row sha256: `20539613ecd6b6d4f60eb54c91cd4e43268d7da91958270959c04d1e102d2c6e`
- target-row record layout: `u32 stream state index`, `u32 terminal ordinal`, `u8 k`, `u8 zero`, then `k` little-endian `u16` first-discovery representative line masks
- rows are emitted only when a definition edge first creates a dense child (`k=6..11`, support at least 12)

## Certificate artifacts

Compressed index-width artifact:

- `/tmp/d13mp002_dvwm_cyclic.bin`
- size `7,175,470` bytes
- sha256 `04db183fbefdd77827b99cebeeb47b4c14a82abad09d4489ffe796ee903c0ba2`

Fixed-stride kernel-friendly artifact:

- `/tmp/d13mp003_dvwm_cyclic.bin`
- size `14,324,608` bytes
- sha256 `0fe88296df6892877cf7e1817726cffba667508b6ec1fcb8089a2ff37ec52b4b`

Both independent validators report:

```
VALID rows 7157240 valid 7157240 greedyfail 0
```

## Byte format

Common header:

- 8-byte ASCII magic `D13MP002` or `D13MP003`
- `u32` row count
- `u32` permutation count `1264`
- then `1264` packed permutations, each one little-endian `u64` with five bits per vertex: bits `5x..5x+4` are the image of vertex `x`

For `D13MP002`, one variable-width permutation index follows per target row: one byte for indices `<255`; byte `255` followed by little-endian `u16` otherwise. For `D13MP003`, every row has fixed little-endian `u16` permutation index.

The permutation table is generated from `/tmp/d13g1264_perms.bin`, whose sha256 is `468238b3634d6763fba5550eadfa5c7c595ea1f226765e9881f925153abc881f` (the existing 64+200+1000 deterministic table).

## Exact row semantics

For each target row in target-row order:

1. take its permutation index and apply that permutation to every line mask;
2. compute cyclic color availability: color `c` is available for block `u` exactly when, for every endpoint `x∈u`, the cyclic partner `z=(c+13-x) mod 13` is either `x` or pair `{x,z}` is already covered by a big line;
3. assign colors greedily in input block order, taking the numerically first available color not used by an intersecting earlier/later assigned block;
4. validate exact cyclic obstruction semantics independently: intersecting blocks have distinct colors, and for every endpoint/color the required cyclic partner pair is not fit into the big-line family.

Input-order greedy succeeds on every row. No hard-row fallback or extra color payload is required.
