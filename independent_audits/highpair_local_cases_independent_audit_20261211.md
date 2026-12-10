# Independent audit: high-pair local cases and master dichotomy (2026-12-11)

Artifacts independently compiled rc0, clean three axioms, no warnings:

- `LowcliqueHighPairLocalCases.lean` (initial sha256 `178478a1...` before the local refinement added here).
- `LowcliqueCriticalOrHighPairDichotomy.lean`.

Audit findings:

1. R1's original `highPairDegree_local_cases` proves only the coarse arithmetic trichotomy. Its doc/comment message stronger claims about exact size correspondence and two triples were not yet exposed as theorem content.
2. This session added `highPairDegree_local_cases_refined`, which does expose those stronger facts:
   - `r=1` gives a unique incident large block with size/pair-degree `(3,10)`, `(4,9)`, or `(5,8)`;
   - `r=2` gives two distinct triples and pair-degree exactly eight.
3. `LowcliqueCriticalOrHighPairDichotomy` now connects function-style five-colorings to graph `Colorable 5`, extracts a vertex-critical block core in the non-five-colorable lane, and strengthens the core order to `6/8/9/10/11` using exact-H4 cost arithmetic. The alternative lane is a vertex with peeled pair-degree at least eight.

These are semantic master-split interfaces only; they do not solve the high-pair constructive coloring lane.

## Exact-H4 packaging update

`criticalCardCases_or_h4PeeledHighPair_of_exactH4` is now also formalized rc0/clean. It consumes the exact reduced-H4 peeled-core existential and returns either:

- a vertex-critical large-block core of order `6/8/9/10/11`; or
- the same peeled core packaged as `IsH4PeeledCore`, together with a vertex of pair-degree at least eight.

This is the clean master case split that upstream can instantiate before invoking highclique/lowclique355 catalog completeness or high-pair constructive coloring.

## General-k chromatic refinement audit

Updated `LowcliqueColorableMasterSplit.lean` sha256 `9a5e0288a0650a43db3bcd2d025ae0c3e4a9ed867eacb501c6a87a281acc52fe` independently compiled rc0/clean. It is backward compatible: all downstream refined local-case and master-dichotomy files still compile unchanged rc0/clean.

The new implication is correct in the direction proved: for any fixed proper `k`-coloring, H4 negativity implies some vertex with `13≤k+pairDeg_S(v)`. Caution: this does **not** by itself prove the claimed equivalence “H4 negative iff χ+M≥13.” The negative existential is quantified over all `k` and all proper `k`-colorings, while `χ+M≥13` is only a scalar chromatic/maxdegree condition. It is a useful necessary filter, not yet a characterization.

## Pair-edge slack arithmetic audit

R1's updated local-cases artifact sha256 `0b75d4016a9554625a91813a9bbee0632d6d8d2761f6ac15780e8791aad1cc36` was merged here with the independently added refined trichotomy preserved. The merged file compiles rc0/clean. The arithmetic theorem `pair_edge_five_color_slack_arithmetic` itself is correct as a numerical consequence of `pairDeg+2r≤12`.

Important semantic caveat: the displayed inequality is an edge-wise *average/sum* slack shape, not by itself the standard greedy list-edge-coloring requirement. For a pair edge `uv`, a greedy line-graph criterion would compare the large-color list lower bound `13-min(5,r_u+r_v)` with the line-graph degree bound `(pairDeg u-1)+(pairDeg v-1)+1`; that stronger inequality is not implied by the arithmetic theorem. Thus this artifact is useful arithmetic preparation, but it does not yet establish that the needed list-edge-coloring slack exists, and no sufficiently strong exact list-edge-coloring theorem has been identified.
