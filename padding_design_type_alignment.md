# Alignment of padding-classification type indices with handwritten PBD labels

The finite `PaddingClassification.lean` artifact uses its own `designOf ty` index order.  This is
**not identical** to the handwritten census labels `D0,...,D9` for types3–6.  The exact orbit
match is:

```text
padding type 0 → handwritten D0   permutation (0,1,2,3,4,5)
padding type 1 → handwritten D1   permutation (0,1,2,3,4,5)
padding type 2 → handwritten D2   permutation (0,1,2,3,4,5)
padding type 3 → handwritten D3   permutation (0,1,2,3,5,4)
padding type 4 → handwritten D5   permutation (0,1,2,3,5,4)
padding type 5 → handwritten D6   permutation (0,1,2,3,4,5)
padding type 6 → handwritten D4   permutation (0,1,2,3,4,5)
padding type 7 → handwritten D7   permutation (0,1,2,3,5,4)
padding type 8 → handwritten D8   permutation (0,1,2,5,3,4)
padding type 9 → handwritten D9   permutation (0,1,2,3,4,5)
```

Thus the surviving padding types `4,6,7,8,9` correspond respectively to handwritten design
labels `D5,D4,D7,D8,D9`.  This agrees with the min-cost survivors `D4,D5,D7,D8,D9`; only the
ordering of `D4,D5,D6` in the computational index differs.

The permutations above were obtained by brute-force comparison of six-bit design-mask orbits
under all720 permutations of `Fin 6`.  They are orientation data for the upcoming Lean bridge:
the census theorem can output handwritten labels, while padding classification consumes padding
type indices after applying the corresponding fixed permutation.

This table prevents a real integration error: directly identifying `padding type4` with
handwritten `D4` would swap the distinct triangle-packing types `D4,D5,D6`.
