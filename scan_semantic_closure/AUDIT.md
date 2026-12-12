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
