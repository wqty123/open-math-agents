# DVLM0006: candidate-major transposed bitplane lane prototype

Status: exact lane encoding of the validated candidate-major DVCM0006 transition stream.  The lane
transformer and inverse checker both pass.  This is a kernel-format prototype, not yet a frozen
certificate format.

## Result

```
edges                    9,255,517
references                1,999,142
nonidentity references    1,877,855
raw bytes                20,293,208
raw sha256 ce7c8e9886388c6b49c68a0a11731cddf697733360f8ec14b2151dfa36af748d
inverse check            VALID lanes exact
```

The lane file is smaller than byte-interleaved candidate-major DVCM0006 (28,397,992 bytes), but
larger than the theoretical entropy coding.  Its advantage is computational: all fields are already
transposed into bitplanes and lane widths are padded to multiples of 4096 bits.

## Layout

All byte strings use little-endian bit order: lane ordinal `q` is bit `q % 8` of byte `q / 8`.
When interpreted as a little-endian binary Nat, this is exactly `testBit q`.

Header:

```
offset  size  contents
0       8     ASCII "DVLM0006"
8       4     u32 num_states = 7,256,376
12      4     u32 num_edges = 9,255,517
16      4     u32 num_references = 1,999,142
20      4     u32 num_nonidentity_permutations = 1,877,855
24      4     u32 edge lane width W = 9,256,960 bits
28      4     u32 reference lane width WR = 2,002,944 bits
32      4     u32 permutation lane width WP = 1,880,064 bits
36      4     u32 reserved zero
40      48    u32 level_count[12]
```

Lane widths are padded up to multiples of 4096 bits.  Then, concatenated in order:

1. two edge-type bitplanes of `W` bits each;
2. 23 child-index bitplanes of `WR` bits each;
3. 52 permutation-bit planes of `WP` bits each.

Edge type is binary-coded:

```
00 definition
01 identity reference
10 nonidentity permutation reference
11 invalid
```

The reference lanes are indexed only over references (types 01/10), not over all edges.  The
permutation lanes are indexed only over nonidentity references.  Bits beyond the exact count up to
the padded width are zero in the current artifact; validators may either enforce or ignore padding,
but the format should freeze one choice.

Plane `z` stores bit `z` of the corresponding little-endian integer field:

- child planes: bit `z` of the 23-bit child state index;
- permutation planes: bit `4x+y` of the packed permutation, where vertex `x` image is the 4-bit
  field at bits `4x..4x+3`.

## Why this exists

The byte-interleaved format forces kernel code to extract types/indices/permutation bits edge by
edge.  This layout is intended for direct Nat bitplane reflection and fixed-width chunking.  The scan order is still the candidate-major DVCM0006 order; the lane layout only changes storage/extraction, not semantics.

## Important limitation

This artifact encodes the same transition payload as DVCM0006.  It does not by itself implement or
verify the scan semantics; `validate_dvfec0006_incdirect.cpp` remains the semantic replay checker for the
underlying interleaved stream.
