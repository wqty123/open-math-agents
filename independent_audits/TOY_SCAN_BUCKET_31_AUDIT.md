# Toy scan bucket candidate: exact bucket key 31

Bucket key 31 is a much better scan/mem-oracle canary than bucket 757.

## Why the coverage side is trivially small

Direct exhaustive labeled enumeration of all valid families with bucket key below 1024 shows:

- exact bucket 31 contains exactly **one labeled valid family**;
- that family is the singleton parent row `[31]`;
- mask 31 is the size-5 line `{0,1,2,3,4}`;
- the family has cost 9 and support 5.

Because vertices 10, 11, and 12 have individual weights at least 1024, no family with bucket key below 1024 can use them. Thus the low-code enumeration is complete for bucket 31. Unlike bucket 757, this is a direct labeled census, not merely a type0 representative count.

## Why the scan side is still meaningful

The singleton parent has **406 positive scan insertions**:

- candidate size must be 5;
- candidates are exactly the size-5 lines intersecting the parent in at most one vertex;
- 350 intersect the parent in one vertex;
- 56 are disjoint;
- every child has cost 18.

The children lie outside bucket 31 because row masks are positive and insertion strictly increases the integer row-mask sum. Therefore the endpoint does not require scan closure from the children. The root is also outside the bucket. Dense coloring is vacuous because support is only 5.

## Real stream witness structure

Independent extraction from `/tmp/sicm0001.bin` gives:

- parent state id `3`, rows `[31]`;
- exactly 406 positive scan edges;
- 2 type0 identity-definition edges;
- 404 type2 nonidentity permutation-reference edges;
- only **2 distinct child representatives**:
  - state 12, rows `[31,481]`, hit by 350 one-point-intersecting insertions;
  - state 15, rows `[31,992]`, hit by 56 disjoint insertions;
- 405 distinct permutation-index payloads across the 406 edges.

This is close to ideal for a scan+mem-oracle canary: coverage/catalog completeness is tiny, but the positive scan workload is nontrivial and exercises permutation transport, repeated references to the same representatives, canonical child rows, and exact fixed candidate-order witness consumption.

## Orbit-key caveat is avoided here

A size-5 line has bucket key equal to its mask. The only size-5 line with mask 31 is `{0,1,2,3,4}` itself, so no nontrivial vertex permutation of the parent remains in bucket 31. Thus this toy avoids the non-orbit-invariant shard ambiguity while still testing the scan/mem-oracle machinery.

## Suggested canary target

Use `LO=31`, `HI=32`, base catalog rows containing at least:

- root `[]`;
- parent `[31]`;
- child representative `[31,481]` (`state12`);
- child representative `[31,992]` (`state15`).

The scan node should be parent `[31]` with the extracted 406-entry permutation-index stream. The permutation table contains identity plus the transcoded nonidentity stream permutations. The full extraction is in `parent31.out`; the extraction/transcoding script is `extract_parent31.cpp`.

## Lean replay result: full witness stream validated

The complete 406-edge witness list has now been replayed through the scalar Lean rows-stream checker in `ToyScanBucket31StreamTest.lean`:

- 406 positive insertions are consumed in exact `candCost (candList [])` numeric candidate order;
- 405 distinct transcoded permutation payloads (including identity) all pass `permOK`;
- derived child rows hit exactly the two canonical representatives `[31,481]` and `[31,992]`;
- `toy31Nodes_sat` depends only on `[propext]`;
- the semantic theorem `toy31ScanStep_bucket31` has exactly the standard axioms `[propext, Classical.choice, Quot.sound]`.

Important format correction: the extraction order in the raw generator stream is size/candidate recursion order, but the Lean checker consumes positive candidates in the numeric order of `candList []`. Reordering the witness indices by numeric candidate mask was necessary and sufficient.

## Coverage uniqueness formalized

`L3Bucket31Coverage.lean` now proves directly in Lean:

```lean
theorem bucket31_family_unique (F : Fam13) :
    ValidBigline F → bucketCode F = 31 → F = bucket31Family
```

The proof uses weighted incidence double counting. The only arithmetic profiles compatible with bucket sum 31 are:

1. incidence `(1,1,1,1,1)` with one line, forcing exactly the full 5-point line;
2. incidence `(3,2,2,2,0)` with three lines, impossible because all lines share vertex 0 and two of them would also share vertex 1, violating linear intersection at most one.

This is not merely a C++ census now; it is a Lean theorem with standard axioms.

## Complete toy endpoint assembled

`ToyScanBucket31StreamTest.lean` now proves:

```lean
theorem toy31LeafEndpoint : LeafEndpoint 31 32
```

with only `[propext, Classical.choice, Quot.sound]`. The assembly includes:

- root membership;
- validity of all four catalog representatives;
- orbit-input scan closure inside exact bucket `[31,32)`;
- literal coverage from the uniqueness theorem;
- dense coloring vacuously, because all catalog representatives have at most two lines.

The full artifact compiles scalar/unoptimized in about **22.0s / 5.63GB**. This is the first end-to-end scan+coverage LeafEndpoint toy closure in the audit environment.

## Remaining caveats

This is still not a production `tools/check.sh` leaf:

- it uses audit/prototype imports and scalar rows, not plane-native/chunked computation;
- the scalar replay is far above the performance gates;
- it is not wrapped in exact reduction import discipline;
- production sharding still must solve the general non-orbit-invariant bucket-key problem outside this specially chosen bucket.

Nevertheless, it validates the full endpoint semantics and the scan/permutation/mem-oracle witness architecture end to end.
