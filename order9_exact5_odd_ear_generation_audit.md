# Connected-complement order9 exact5 catalog generated through odd ears

## Result

The connected-complement/indecomposable order9 exact5 catalog has been independently regenerated
using the factor-critical/odd-ear route.  (The file `exactcrit_n9_r5.graph6` was already present in the
artifact handoff branch, although absent from some peer VMs.  The new odd-ear output matches it
228/228 up to exact graph isomorphism, so this is an independent structural validation rather
than merely restoration of a missing file.)

```text
factor-critical maxdeg4 order9 exact-iso types: 4,717
connected-complement exact5 types:              228
triangle-count distribution:
  0 triangles: 170
  1 triangle:   43
  2 triangles:  13
  3 triangles:   1
  4 triangles:   1
edge-count distribution:
  9:1, 10:5, 11:23, 12:55, 13:70, 14:50, 15:18, 16:4, 17:2
```

Within the connected-complement layer, this exactly matches the handoff census
`exactcrit_n9_r5.graph6` row-for-row up to isomorphism;
the triangle distribution also matches the previously reported census.
Artifacts:

```text
gen_fc9.cpp                         odd-ear + chord-closure generator
filter_fc9_exact5.py                independent exact5/filter validator
g9_exact5_generated.hex             exact-iso representatives, adjacency hex
g9_exact5_generated.graph6          same rows encoded as graph6 (not canonicalized)
```

## Generation chain

For an exact5-critical order9 graph `G` with connected complement `H`:

1. criticality gives `δ(G)≥4`, hence `Δ(H)≤4`;
2. Stehlík's critical-cover theorem gives perfect matchings in every `H−v`;
3. therefore `H` is factor-critical;
4. Lovász's odd-ear theorem says every factor-critical graph has an odd-ear decomposition;
5. length1 open ears are chords and can be postponed, so every such `H` is a chord supergraph of a
   vertex-expanding odd-ear skeleton.

The generator allows initial odd cycles lengths3/5/7/9 and both open and closed odd ears, with
maximum degree4.  Counts before chord closure:

```text
skeleton order3:   1
skeleton order5:   3
skeleton order7:  15
skeleton order9: 159
```

Chord closure statistics:

```text
chord additions considered: 1,368,595
local exact-iso rows:          34,011
final exact-iso types:          4,717
```

Every one of the4,717 final types was independently verified factor-critical (`fcbad0`).

## Exact5 filter

For a connected factor-critical order9 graph `H`, a perfect matching of `H−v` is a four-clique cover, so
`G−v` is4-colorable.  Adding back `v` as a singleton gives a five-clique cover of `H`, hence
`χ(G)≤5`.  Therefore exact5-criticality is equivalent to the absence of a four-clique cover of
`H`.  The filter brute-force checks this cover obstruction and yields exactly228 types.

## Caveats

- The graph6 rows are representative labelings, not nauty canonical forms; uniqueness was
  established by exact graph-isomorphism deduplication.
- This is **not** an unrestricted order9 exact5 census.  It is only the
  connected-complement/indecomposable layer used by join-factor decomposition.  For example,
  `G = K1 join W7` is exact5-critical but has disconnected complement and is outside this catalog.
- This independently validates the existing connected-complement order9 catalog source, but
  completeness still depends on the odd ear theorem and on correctness of the skeleton+chord
  separation argument.
- Chord closure is much smaller than the order11 problem but still not a kernel-sized proof by
  itself.  The structural theorem chain is the important compression.

## Cross-order validation: order7 exact4

The same odd-ear/chord closure method was run at order7 with maximum complement degree3:

```text
skeleton counts: order3=1, order5=2, order7=6
factor-critical maxdeg3 types after chord closure: 15
connected-complement exact4 types:               7
```

All7 match `exactcrit_n7_r4.graph6` up to exact graph isomorphism in both directions
(`hits7 back7 missing0`).  This validates the method on a second independent census.  Script:
`validate_fc7_odd_ear.py`.
