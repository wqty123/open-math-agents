# Erdos19 scan/reference stream manifest

This manifest pins exact hashes, layouts, and ordering conventions. The basename
`sicm0001_edges.bin` is not sufficient: at least two incompatible layouts have appeared
under the same name on different VMs.

## Expanded edge stream used in this workspace

- path during audit: `/tmp/sicm0001_edges.bin`
- size: `303954432` bytes = `12664768 * 24`
- sha256: `fc9f0cc8f8eaaf04fb115d2ff628542abff6314a50a88f03e38805b23defe43a`

Each 24-byte record, little-endian:

| offset | size | meaning |
|---:|---:|---|
| 0 | 4 | parent discovery id |
| 4 | 4 | child discovery id |
| 8 | 2 | inserted candidate row mask |
| 10 | 1 | edge type: `0` definition, `1` reference |
| 11 | 5 | zero padding |
| 16 | 8 | raw52 permutation for type 1; zero for type 0 |

Raw52 permutation nibble `4*x` is the output label of input vertex `x`.
For type 0, the effective permutation is identity.

First record hex:

```text
00000000 01000000 0700 00 00 00000000 0000000000000000
```

It means parent 0, child 1, candidate `0x0007`, type 0.

## Compact size/intersection stream

- path during audit: `/tmp/dvfec_sizeinter.bin`
- size: `77565493` bytes
- sha256: `76e03fe011b90ea7b49f41d0bd55ab205ed5f9509492eca5a56c19562b101ab5`
- magic: `DVFECSI01` (9 bytes, no separate header payload)

The stream is parent-major and contains no parent field. Parent identity is implicit
in deterministic traversal of the type0 discovery tree. For each parent, candidates
are scanned in size groups `3,4,5`; within each size, masks are generated in ascending
lexicographic vertex-tuple (colex-like) order, not numeric mask order.

Record encodings after the 9-byte magic:

- type `0`: one byte total; child is the next undiscovered discovery id;
- type `1`: `01` then child discovery id as 4-byte little-endian, then raw52 permutation
  as 8-byte little-endian.

Independent validation result:

```text
DONE states 7256376 trans 12664768 defs 7256375 refs 5408393 bad 0 extra 0
candidates 231703329 legal 45108155
```

## Discovery-to-catalog order

- path during audit: `/tmp/sicm0001_order.bin`
- size: `29025504` bytes = `7256376 * 4`
- sha256: `720311d1e23189612de49fc551be2d26cfd96033cb0c909de844911f15e4e5c9`
- content: little-endian `uint32` catalog row index for each discovery id.

## Dense terminal rows

- path during audit: `/tmp/target_rows_sicm0001.bin`
- size: `217762204` bytes
- sha256: `81f8cf938434b6634ce161a232113b8c78834463eed4d213c01170f175bacc24`

Record format used by the cyclic validator: catalog row id `uint32`, ordinal `uint32`,
row count `uint8`, reserved `uint8`, then that many little-endian `uint16` row masks.

## Compact cyclic terminal oracle table

- path during audit: `/tmp/d13mp002_sicm_cyclic.bin`
- size: `7175470` bytes
- sha256: `046cceb359c44b8da9c6634a9306090238bc82b4fafe47264306d2740943e8f7`
- magic: `D13MP002`
- header: row count `uint32`, permutation count `uint32`
- then permutation count many 8-byte little-endian packed pos5 permutations
- then one permutation index byte per target row; byte `255` escapes to a two-byte
  little-endian index

Independent validation result:

```text
VALID rows 7157240 valid 7157240 greedyfail 0
```

## Candidate-order incompatibility to resolve

The scalar Lean catalog interface historically uses

```lean
candList [] = (List.range 8192).filter (legalBits [])
```

which is numeric mask order. The compact scan stream generation order is size-major
lexicographic vertex-tuple order. These diverge at the third root candidate:

```text
stream/colex: 7, 11, 19, 35, ...
numeric:      7, 11, 13, 14, ...
```

Therefore witness consumption must either:

1. reorder/remap witness entries to the Lean `candList` numeric order, or
2. replace the Lean candidate enumerator with an exact executable version of the
   stream's size-major lexicographic-tuple order.

This is a production format decision, not a mathematical gap. The expanded 24-byte
stream stores explicit parent/child/candidate fields and can be reordered freely;
the compact stream's definition-child numbering is order-dependent and cannot simply
be shuffled without remapping discovery ids.
