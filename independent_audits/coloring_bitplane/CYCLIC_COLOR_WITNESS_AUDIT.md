# Cyclic color witness audit

Date: 2026-12-12

## Result

For all 1000 rows in `CanonicalScale1000ChunkMatrix.lean`, the active implicit-pair
colors in the explicit active-order packed certificate can be reconstructed exactly by
a row-local permutation `p` of `0..12` using the round-robin rule

```text
color({u,v}) = (p u + p v) mod 13
```

No row failed. The active implicit-pair count in this sample is:

```text
min 45 / mean 45.634 / max 60
```

The same test on the 32 real canonical hard rows in `BPConstructorBatch32.lean` also
passes 32/32. Big-line colors do **not** follow the same sum rule; they still need
separate certificate data.

## Soundness boundary

This is not a semantic shortcut and does not contradict the earlier modular-sum
warning. The permutation is only certificate witness data used to reconstruct the
same explicit colors. The plane collision checker still validates every intersecting
object pair. If reconstruction exactly matches the explicit certificate, the derived
certificate is the same certificate, so soundness does not depend on proving that a
modular coloring is proper in general.

The scan insertion permutation cannot be reused as this color witness. In the scan
micro witness, the packed scan permutations decode to identity or a small swap, while
the color witness permutation is different. Kernel independently confirmed that the
first scanmem permutation words are absent from the D13MP002 cyclic permutation-word
population.

## Payload estimate

The 1000-row active certificates average about 55.845 completion objects/row, hence
about 223.38 color bits/row. Big lines average about 10.213/row, hence about 40.85
big-color bits/row.

```text
raw permutation nibbles:  52 + 40.85 = 92.85 bits/row  (~58% saving)
Lehmer permutation index: 33 + 40.85 = 73.85 bits/row  (~67% saving)
```

`13!` requires 33 bits, not 32. Raw nibbles may be preferable if Lehmer decoding is
expensive in the kernel.

## Reproduction

See `test_cyclic1000.py` in this directory. The test parses the Lean rows, extracts
active implicit-pair colors in `completeBlocks` order, and solves the permutation
constraints by backtracking. Runtime is about 1.7 seconds for 1000 rows.

## Remaining production questions

1. Prove or exhaustively validate coverage for all 7,157,240 canonical target rows,
   not just this stride sample.
2. Implement plane-native addition/modulo-13 color derivation or an equally cheap
   chunked bitmask-native constructor.
3. Reflect the construction to the existing fixed-slot coloring theorem without
   scalar per-lane `Finset` replay.
4. Decide raw-permutation versus Lehmer-index encoding based on actual kernel cost.
