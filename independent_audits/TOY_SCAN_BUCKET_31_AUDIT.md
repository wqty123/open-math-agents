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

## Remaining validation caveat

The permutation positions in `parent31.out` were transcoded from raw 4-bit stream labels into the Lean `pos` 5-bit format by bit-spacing. The first two sample entries were independently spot-checked: candidates 737 and 1249 both map parent/child rows onto `[31,481]` under the listed permutations. The whole 406-edge witness list still needs to be replayed through the Lean rows-stream checker.
