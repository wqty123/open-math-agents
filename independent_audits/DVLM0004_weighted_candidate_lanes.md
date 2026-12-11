# DVLM0004 weighted candidate-major transposed lanes

Status: exact transposed bitplane encoding of the validated weighted candidate-major `DVWM0004` transition stream. Intended as the kernel-friendly storage format for bitplane replay; `DVWM0004` remains the byte-level semantic anchor.

## Result

```
edges                    12,666,227
references                5,409,852
nonidentity references    3,805,636
raw bytes                43,483,736
raw sha256 ede2920aa1a7ed927e958da3f153e357b687d7814888f4f27fbca148407e9ea9
xz sha256  fb127907acf2e0a799673a003544ef72dff4997e8cda810a6322c3428595ca53
inverse check            VALID lanes edges 12666227 R 5409852 P 3805636 types 7256375,1604216,3805636
```

## Layout

Magic is ASCII `DVLM0004`. Lane bit order is little-endian: lane ordinal `q` is bit `q % 8` of byte `q / 8`, corresponding exactly to Nat `testBit q` in a little-endian binary interpretation.

Header fields after magic:

```
u32 num_states = 7,256,376
u32 num_edges = 12,666,227
u32 num_references = 5,409,852
u32 num_nonidentity_permutations = 3,805,636
u32 edge lane width W = 12,668,928 bits
u32 reference lane width WR = 5,410,816 bits
u32 permutation lane width WP = 3,809,280 bits
u32 reserved zero
u32 level_count[12]
```

Widths are padded to multiples of 4096 bits. Payload order:

1. two edge-type bitplanes of `W` bits each;
2. 23 child-index bitplanes of `WR` bits each;
3. 52 permutation-bit planes of `WP` bits each.

Edge type coding: `00` definition, `01` identity reference, `10` nonidentity permutation reference. Reference planes are indexed only over references; permutation planes only over nonidentity references. Padding bits are zero.

Plane `z` stores bit `z` of the corresponding field: child planes use the 23-bit child state index; permutation plane `4x+y` stores bit `y` of vertex `x`'s four-bit image.

## Semantics and limitation

Scan/emission order is exactly the candidate-major `DVWM0004` order. This artifact changes only storage/transposition, not semantics. It does not itself implement scan validation; `validate_dvwm0004.cpp` remains the semantic replay checker for the underlying interleaved stream.
