# Batch bitplane permutation validation prototype

This prototype validates all 8,159 permutation words in worst v4 scan shard0 in
5.19s/RSS6880876KiB rc0. The negative-control variant, which flips one low plane bit
and separately one high plane bit in the first block, also compiles rc0 in
5.20s/RSS6883212KiB and proves the corrupted blocks reject.

## Representation

Group permutation entries in blocks of 64. For each block emit five 832-bit plane
words, one for each output-position bit `b=0..4`. Within each plane word there are
13 consecutive 64-bit slices, one per output position `i`; bit `j` of slice `i` is
bit `b` of position `i` in permutation entry `j` of the block.

The bit count is identical to entry packing: `5*832 = 4160 = 64*65` bits per full
block. Hex payload size is essentially unchanged, but validation becomes lane-parallel.

## Validation algorithm

Range validation is bitwise:

```text
badRange = p4 ||| (p3 &&& p2 &&& (p1 ||| p0))
```

assuming bit4 clear, values 13/14/15 are exactly those with bits `8+4+(2 or 1)`.
Distinctness uses 12 circular rotations of the position dimension by `64*k` bits.
For each rotation, form the OR of the five bitplane XORs. If all positions differ,
that OR is all ones; any zero bit is an equal pair. This validates 64 permutations
simultaneously.

Final partial blocks are padded with identity permutations. Since the padding is
valid, validating the padded block implies validity of all real lanes.

## Production consequence

Scalar per-entry validation cost was 55-60s/13.4-13.6GB for shard0 even after
constant-time bit slicing. Batch plane validation is effectively free above the
fixed import baseline. Therefore the production scanstream generator should emit
transposed permutation planes natively, not scalar 65-bit entries plus `permAt`
lookup, wherever the scan checker is bitplane-native. The binary v4 artifact can
remain unchanged because transposition is lossless and reproducible at generation
time.
