# Cyclic coloring semantic chain audit

Date: 2026-12-12

## Key finding

The main semantic mathematics for cyclic round-robin coloring already exists.
It does not need to be rewritten from scratch.

Two existing components are particularly important:

1. `CyclicCoveredRoundRobinGlue.exists_coloring_of_cyclicCoveredSafe_largeColors`
2. `ExactH4CompletionReconstruction.semanticPairCompletion_image_equiv`

Both compile independently with only the allowed axioms.

## Existing cyclic glue

`CyclicCoveredRoundRobinGlue.lean` proves:

```text
exists_coloring_of_cyclicCoveredSafe_largeColors
```

Its meaning is exactly the cyclic certificate soundness theorem:

- large blocks receive explicitly assigned colors `cl`;
- pair blocks receive the cyclic color `cycColor13 x y = x+y` in `Fin 13`;
- intersecting large blocks must have distinct colors;
- every large-block color must be safe in the round-robin sense;
- covered pairs are absent from the pair family;
- then the union of large and pair families has a proper coloring.

The theorem already includes pair-pair properness through
`cyclic_pair_color_proper`, so no 78×78 pair collision computation is needed.

## Correspondence to the new plane checker

The new `BitplaneCyclicColoringCompute` checker validates exactly the computational
counterparts of the cyclic-glue hypotheses:

| cyclic glue hypothesis | plane checker counterpart |
|---|---|
| intersecting large blocks have distinct colors | `largeLargeBadPlane = 0` |
| large color is round-robin safe | `largePairBadPlane = 0` |
| pair family consists of uncovered pairs | `coverPairPlanes` |
| pair colors are cyclic | `(u+v)%13` in the permuted frame |
| pair-pair properness | `cyclic_pair_color_proper` |

The safety correspondence is direct. If `x` lies in a large block `B` of color
`c` and its cyclic partner `y` is not covered together with `x` by any large
block, then `{x,y}` is an active implicit pair of color `c` intersecting `B`.
That is exactly what `largePairBadPlane` rejects.

## Completion/relabeling infrastructure

`ExactH4CompletionReconstruction.lean` already provides:

```text
image_decode_completeBlocks_maskList
semanticPairCompletion_image_equiv
```

The first theorem identifies decoded computational `completeBlocks` with the
semantic pair completion. The second proves that semantic pair completion is
equivariant under vertex relabelling. These are exactly the components needed
to move between original row masks and the cyclic/permuted frame.

## What remains missing

The remaining gap is not the core mathematical coloring argument. It is the
plane extraction/reflection layer:

1. extract lane-wise valid permutations from `permDigitsBadPlane = 0`;
2. extract transformed large block masks from `applyPermMaskPlanes`;
3. extract big colors from color bitplanes;
4. prove lane-wise `largeLargeBadPlane = 0` implies `hlargeproper`;
5. prove lane-wise `largePairBadPlane = 0` implies `cyclicCoveredSafeColor`;
6. identify the uncovered-pair family with `uncoveredPairLines`;
7. transfer proper coloring back along the permutation using
   `semanticPairCompletion_image_equiv` and the completion reconstruction
   theorems.

This is substantial engineering, but it is now a well-specified reflection
problem rather than an open mathematical problem.

## Supplementary object bridge

A small additional artifact, `RoundRobinObjectBridgeTest.lean`, proves at the
decoded `pairMask` object level that distinct intersecting round-robin pairs
have different colors. It may still be useful for bitmask-level reasoning, but
the higher-level `CyclicCoveredRoundRobinGlue` already contains the preferred
semantic pair-pair theorem.

## Assessment

The coloring architecture is closer than it initially appeared:

- finite certificate existence: solved and validated for all target rows;
- compute-layer hard gate: independently replicated and scalable to width8192;
- cyclic semantic proper-coloring glue: already exists and is axiom-clean;
- remaining blocker: plane-wise extraction/reflection plus integration with
  scan/catalog and the final reduction target.
