# Bucket31 plane-native compute audit

Date: 2026-12-13

## Artifact

`BitplaneBucket31Compute.lean` plus generated data leaves `B31RawPlane32.lean`,
`B31RawPlane512.lean`, and `B31RawPlane8192.lean` implement a lane-parallel scan/reference
checker for the same 406 positive bucket31 insertions validated scalar-wise in
`ToyScanBucket31StreamTest.lean`.

Each active lane carries:

- 13 lane-varying candidate vertex planes;
- 13×4 lane-varying inverse-permutation digit planes;
- one child-selector bitplane selecting target rows `[31,481]` vs `[31,992]`;
- fixed parent planes for row mask31.

The compute checker validates, plane-wise:

1. candidate cardinality exactly 5;
2. intersection with the size-5 parent at most 1;
3. lane-local permutation digit validity and distinctness;
4. lane-varying permutation mux of `[parent,candidate]` unordered-equal to the mux-selected
   canonical child row planes;
5. exact active-lane mask.

For bucket31 these conditions are sufficient at compute level because the parent is a
singleton size5 line: tied scan arithmetic is degenerate, and every child has cost18.

## Measurements in the audit dependency environment

| width | active lanes | result | time | max RSS | checker axioms |
|---:|---:|---|---:|---:|---|
| 32 | 32 | rc0 | 1.22s | 1.81GB | `[propext]` |
| 512 | 406 | rc0 | 1.38s | 1.81GB | `[propext]` |
| 8192 | 406 | rc0 | 1.21s | 1.81GB | `[propext]` |

The 512/8192 files are only about 6.5KB because planes store bits only for the 406 real
witness lanes. Runtime is essentially flat in width, as expected for bitplane parallelism.

## Interpretation and caveats

The compute increment is extremely small: a file merely importing `BitplaneBucket31Compute`
already takes about **1.05s/1.74GB** in this audit environment. Thus almost all measured
time/memory is dependency/reflection-closure loading, not the `decide+kernel` compute.
The raw width32 total is already under 2s but above the strict 1.2GB gate solely because
of the current unminimized import closure.

The checker itself is pure Nat/Bool bitplane computation and has no per-lane Finset or
`Fin.mk` construction. This is the right production compute shape. The remaining work is:

1. mini-runtime trimming/inlining of the reflection closure, as kernel already did for
   coloring;
2. pure-Nat row extraction alignment;
3. semantic reflection of scan legality/maximality and reference-orbit equality;
4. finite completeness proof that the 406 lane candidates cover every valid insertion;
5. production reduction/check.sh packaging.
