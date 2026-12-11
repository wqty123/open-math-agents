# Canonical enumeration audit: `gen_biglines_par.cpp` / fixed exact5 enumerator

## Verdict

The chromatic pruning, weight filter, support filter, linear-pair constraint, and vertex/block incidence encoding are mathematically sound for the exact5/H2 enumeration purpose. However, the originally attached `gen_biglines_par.cpp` is **not complete** because it contains the unjustified terminal filter `q.cost >= 15`. The corrected local `gen_biglines_fix.cpp` removes that lower bound and is the version consistent with the reported counts.

## Blocking defect in the attached version

The attached file has:

```cpp
if(sup<12||q.cost<15||q.cost>23)continue;
```

There is no mathematical justification for `q.cost>=15`. Concrete counterexamples exist in the corrected output:

* depth m=6: 2 exact5 canonical classes have cost 12;
* depth m=7: 23 exact5 canonical classes have cost 14.

Therefore the attached parent version is incomplete for exact5. Use only the fixed version/output.

## Correct parts

1. **Weight derivation.** For x3/x4/x5 large blocks of sizes 3/4/5, completeness plus linearity force
   `L.card = m + 78 - (3x3+6x4+10x5)`. Hence `55<=L.card` iff `2x3+5x4+9x5<=23`. The generator's cost function 2/5/9 and upper bound 23 are exact.
2. **Pair-disjointness.** Rejecting a candidate block whose pair-set intersects an existing block exactly enforces linearity: two distinct large blocks cannot share two vertices. Duplicate blocks are also excluded.
3. **Pair completion.** Every large-block configuration extends uniquely to a complete linear space by adding all uncovered pairs as edges, so no additional completeness constraint is missing.
4. **Support pruning.** At a parent of depth `depth-1`, at most `maxd-depth+1` further blocks can be added, each contributing at most 5 new support vertices. The upper-bound pruning is conservative and sound.
5. **Chromatic pruning.** The intersection graph of a partial configuration is an induced subgraph of any extension. If the partial graph is not K-colorable, no extension is K-colorable. Thus pruning non-5-colorable partial states is sound for exact5. Terminal `!colorableK(...,4)` exactly selects chromatic number 5 because all retained states are already 5-colorable.
6. **DSATUR backtracking.** The implementation is a complete exact backtracking search; the saturation/degree ordering is only a heuristic and does not affect correctness.
7. **Nauty encoding.** The incidence graph uses 13 vertex nodes plus `d` block nodes, with the initial partition separating vertices from blocks. This is the standard color-preserving encoding. I independently tested 200 random vertex-permutation/block-order relabelings of depth8 representatives: canonical key invariant in 200/200.
8. **Parallel dedup.** The per-thread then global key merge is logically sound. Output ordering may be nondeterministic, but the represented set is not affected. The `bitset<256>` pair-index fix removes the earlier overflow issue.

## Independent output checks

Corrected exact5 counts:

| depth m | exact5 canonical classes |
|---|---:|
| 6 | 195 |
| 7 | 3,908 |
| 8 | 29,145 |
| 9 | 78,045 |
| 10 | 1,132,852 |
| 11 | 1,127,335 |
| total | 2,371,480 |

Integrity checks on emitted lines passed for all depths 6–11: correct block count, block sizes 3–5, pairwise large-block intersection at most one vertex, support mask equal to union and size 12/13, cost≤23. Cost distributions were consistent; notably depth11 rows all had cost22.

Independent DSATUR rechecks: all depth6/7 rows and 500 random rows from each depth8/9/10/11 were confirmed exactly 5-chromatic (5-colorable and not 4-colorable).

## Scope limitations

1. This enumerator is for exact5/H2 only. It does not enumerate exact4/H1 or χ≥6/H3/H4 terminals. For H3/H4, K=5 chromatic pruning must not be used as a terminal-preserving filter.
2. Critical-core and NoMAF hypotheses are not enforced. The output is a superset of possible counterexample configurations.
3. `gen_biglines_par.cpp` outputs representatives but not canonical keys, parent links, or vertex permutations. The enumeration counts can be audited externally, but the output alone is not a Lean-checkable canonical-completeness certificate. The trace/positive-link variant is needed for kernel-facing witness-chain generation.
4. Canonical correctness ultimately relies on nauty's canonicalization. That is reasonable engineering evidence but not a formal proof unless the enumeration tree and isomorphisms are serialized/certified.

## Critical-core scan

A fast peel scan of exact5 rows gave:

| depth | rows | large blocks missing core | rows with some pair outside core | max missing pairs |
|---|---:|---:|---:|---:|
| 6 | 195 | 0 | 0 | 0 |
| 7 | 3,908 | 0 | 17 | 1 |
| 8 | 29,145 | 0 | 61 | 1 |
| 9 | 78,045 | 0 | 39 | 1 |
| 10 | 1,132,852 | 0 | 1,396 | 1 |
| 11 | 1,127,335 | 0 | 104 | 1 |

Thus all large blocks are always in the maximal peeled core in these candidates, but a small number have exactly one non-core pair edge. Strict validators must therefore use core pair edges, not blindly all uncovered pairs.
