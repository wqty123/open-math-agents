# Bitplane scan semantic closure audit (2026-12-13)

Scope: `BitplaneDerivedUniformTake.lean` and its transitive local dependencies, inlined into one Lean file as a proxy for the per-shard semantic machinery that must be duplicated under OMA lint.

## Compile measurements

- Full inlined closure: 271,061 bytes, `lake env lean` rc0 in 32.34 s, peak RSS 6,781,872 KiB.
- Comment-stripped syntactic DCE closure with roots
  `LaneInput.scanInsertionOK_of_derivedUniformTripleTake_lane`,
  `costOk_of_uniform_triple`, and
  `LaneInput.takePlane_true_of_scanInsertionOK`:
  95,158 bytes after removing `#print` lines, rc0 in 16.03 s, peak RSS 5,884,440 KiB.
- Axiom check of the DCE closure: all three roots depend only on `[propext, Classical.choice, Quot.sound]`.

## Source-integration patches needed for concatenation

These are integration hazards in the local source snapshot, not mathematical counterexamples to the frozen theorem shape:

1. `BitplaneDerivedUniformTake` used `exact hm.1` where `tiedMaxLineConsistent` expects an implication. The local patch is `intro _; exact hm.1`.
2. `E19Atomic.encode_lt` had `simp [encode]` closing the goal before an extra `exact Nat.two_pow_pos n`.
3. `E19Sat.setEqB_toFinset` treated `setEqB` as bitset equality, but the local `setEqB` is the same membership-both-ways predicate as `setEqL`; the proof can be `exact setEqL_toFinset h`.
4. `E19m.MaskPermutationCore.lean` relies on end-of-file to close `namespace E19AtomicMask`; concatenation must insert that `end` explicitly.

## Semantic coverage warning

`scanInsertionOK_of_derivedUniformTripleTake_lane` is exact for triple-candidate scan edges whose parent is pure-triple, but it is not a general mixed-size scan theorem. Canonical type0-edge count: 3,295,375 triple-candidate edges, of which 3,295,374 have a nonempty pure-triple parent; the remaining one is the root insertion. Quad/quint type0 candidates total 3,960,999 and require the mixed-size/tied-argmax path. The empty root family needs a separate base theorem.

## OMA shard-size consequence

The semantic proof infrastructure can fit in roughly 95 KiB per leaf before shard-specific bitplane data and endpoint glue. With packed scan witness payload estimated at up to about 337 KiB per cap32768 shard, the naive worst-case total is already about 432 KiB before decoders, candidate-order checking, catalog lookup, endpoint glue, and comments. This is inside 512 KiB only with careful sharing/minimization; it is not a comfortable margin.

## SIUnion scalar-scan semantic closure (stronger production candidate)

A second concatenation was made for the transitive dependencies of `SIUnionRowsStepInterface.lean` (17 modules, 193,155 bytes before stripping). After comment stripping and syntactic DCE with roots `sat_step_scanStreamRows` and `checkNodeScanStream2_sound`, the closure is only **33,331 bytes** and compiles rc0 in **5.36 s / 6,717,292 KiB RSS**. The roots and `quickScanMask_iff_scanInsertionOK` depend only on `[propext, Classical.choice, Quot.sound]`; `checkNodeScanStream2_sound` itself reports only `[propext]`.

This is smaller and more general than the bitplane-derived uniform-triple closure: the scalar `quickScanMask` reflection already covers mixed candidate sizes 3/4/5, including legality, cost, size dominance, and tied pass. Consequently the production semantic layer should use SIUnion scalar reflection as the soundness target, with bitplanes only as an untrusted or separately reflection-checked computational accelerator. There is no need to duplicate the 95 KiB uniform-triple semantic proof stack in every scan leaf unless that route is specifically retained.

Integration hazards found in concatenation: `E19m.MaxDeletionWeighted.lean` and `E19m.MaskPermutationCore.lean` rely on end-of-file to close namespaces. Inline packaging must explicitly append `end E19WeightedDegreeDeletion` and `end E19AtomicMask`; otherwise later declarations are nested under the wrong namespace.

## cap16384 direct compressed coloring estimate

Exact direct compressed-generation plus comment stripping plus DCE over all 439 cap16384 coloring shards: DCE size min 201,845, p50 548,458, p90 595,988, p99 598,821, max 625,228 bytes; 349/439 are over 512 KiB, mean 550,377. The tightest cases straddle the cap almost exactly: shard126 is under by 338 bytes and shard145 over by 395 bytes. Thus cap16384 is not merely a rankmux artifact and is not viable as the default coloring leaf width; cap12288 remains the production fixed point.

## Mixed-size bitplane scan reflection addendum (2026-12-13)

`BitplaneDerivedMixedTake.lean` now proves both soundness and no-omission for the fully derived mixed-size take plane.  It covers the vacuous tied case where no parent row has candidate cardinality; the older uniform-triple theorem did not cover this case.  Both root theorems depend only on `[propext, Classical.choice, Quot.sound]` in modular compilation.

Closure measurements:

| artifact | bytes | compile | RSS | result |
|---|---:|---:|---:|---|
| `BitplaneMixedClosureInlineTest.lean` | 298,827 | 27.17s | 7,847,124KiB | rc0 |
| comment/print-stripped inline | 281,692 | 20.31s | 7,904,036KiB | rc0 |
| `BitplaneMixedClosureDCETest.lean` | 99,822 | 13.69s | 6,960,336KiB | rc0; both roots standard three axioms |

Production consequence: mixed bitplane reflection is no longer a uniform-triple prototype.  It is the preferred scan filtering/reflection layer; scalar SI scan reflection remains useful as a compact semantic bridge but should not be the per-candidate production filter.
