# SITERM001: terminal/internal split and reference-scope audit

Date: 2026-12-12

## Exact stream split

Using the authoritative ID-bearing `sicm0001_edges.bin` stream (md5 `2d2ec0e9916c076a57b873ff45831d02`) and terminal criterion `child cost >= 22` with line costs `3/4/5 = 2/5/9`, independent reconstruction gives:

```
terminal-target total 10,209,743
internal-target total  2,455,025

terminal type0/1/2 = 6,109,290 / 1,388,550 / 2,711,903
internal type0/1/2 = 1,147,085 /   214,716 / 1,093,224
```

Byte 10 of the edge record is a definition/reference flag, not a semantic type.  Semantic type1/2 are derived from identity/nonidentity raw52 permutation.

## Architectural consequence

Terminal insertion edges are recursion leaves: a cost-22-or-higher child cannot accept another size-3/4/5 line within cost 23.  Therefore terminal edges do not need child IDs, target hints, catalog membership, or reference equality.  It is sufficient to validate terminal coloring of the labeled insertion family directly.

The catalog/reference problem is reduced to:

```
1,147,085 internal type0 constructions
1,307,940 internal references
  = 214,716 identity + 1,093,224 nonidentity
```

This is about 71% fewer nonidentity references than the original all-level count of 3,805,127.  Level-10/cost20 has no internal-target edges.

## Internal permutation clustering

For internal type2 references only:

```
edges 1,093,224 / distinct permutations 102,187
top100 permutations cover 51.6%
group>=64 edge coverage 72.1%, full 64-slot coverage 69.0%
group>=1024 coverage 50.2%, full 1024-slot coverage 47.1%
group>=4096 coverage 38.8%, full 4096-slot coverage 36.3%
```

Most internal type2 edges are at levels 6--9, especially level8 size4 and level9 size3.  High-frequency fixed-permutation unordered coverage is now a plausible main route, with mixed lanes reserved for the long tail.

## Lane-dependent permutation correctness

`PermutationMatrixCore.lean` closes the semantic interface gap for mixed lanes.  Width-parallel row/column one-hot plane validations construct a lane-dependent `Fin 13` equivalence and prove exact `PermPlanesAt`.  Column coverage is unnecessary: row coverage and row disjointness define a function, column disjointness makes it injective, and injectivity on `Fin 13` implies bijectivity.

A generic-lane microshard proves one universally quantified lane theorem rather than separate lane instances.  The first brute-force `fin_cases` validator cost about 13.95s/4.8GB, but `PermutationMatrixCompute.lean` replaces it with recursive Boolean pairwise validators and reflection.  `ReferenceMicroShardMatrixFast001.lean` compiles rc0/official axioms in about 3.53s/1.82GB, so lane-dependent permutation correctness is no longer the main kernel-cost blocker.

## Terminal certificate payload direction

If the 20-permutation greedy terminal method uses the existing cyclic/modular pair-coloring scheme, explicit object colors are not the payload lower bound.  A witness can in principle contain only:

```
fixed permutation index: about 5 bits
large-block colors:      4 bits per block, at most 44 bits
```

This is about 49 bits per terminal state before cursor/metadata, much smaller than explicit 4-bit colors for up to 56 objects.  Fixed89 slots are still the safer first correctness implementation; compacted56 object ordering should be a later optimization because fitting-pair compaction/order is the main soundness risk.


## Internal witness payload and cursor audit

Filtering the original edge stream to internal-target edges and keeping the natural candidate-by-parent scan rows gives 16,415 nonempty rows.  With an optimistic compact bit model (2 bits type, 21-bit internal child hint for references, 20-bit permutation/pool payload), the maximum row is only 12,486 bytes (about 25KiB hex), and the total internal witness payload is about 6.78MB (13.56MB hex).  The 512KiB leaf cap is therefore no longer the main reference-edge constraint.

`scanpos` values in `sicm0001_edgepos.bin` are strictly increasing inside every candidate-by-parent scan row.  They are compacted scan-lane ordinals, not catalog parent IDs or raw qpi indices.  Consequently the edge stream order is already the ordered set-bit order of the scan passplane; plaintext per-edge positions are implementation conveniences, not independent semantic information.  A production cursor can in principle consume passplane set bits in order, or use a small first-position/delta hybrid.

## Critical terminal-target口径 warning

`cost >= 22` is the correct recursion-leaf/internal-catalog boundary, but it is not the final terminal-coloring target set.  `SIFinalReduction.hterm` requires `6 <= K <= 11` and support at least 12, with no cost condition.  Exact reconstruction of all definition-chain states gives:

```
cost>=22 states                 6,109,290
final hterm support>=12 states  7,157,240
both                            6,059,617
cost>=22 but support<12            49,673
cost<22 but support>=12         1,097,623
```

Thus a certificate index covering only cost-terminal states leaves a substantial final-coverage gap.  Conversely, some cost-terminal support<12 states may not be needed by the final theorem.  Terminal success rates must be re-audited under the support-based `hterm` target set.

Object-count audit under the two target sets:

```
cost-terminal objects: 55 = 3,218,153; 56 = 2,891,137; max 56
final-hterm objects:   55 = 3,190,881; 56 = 2,868,736;
                       57 = 471,671;   58 = 486,854;
                       59 = 56,885;    60 = 67,071;
                       61 = 5,909;     62 = 7,735;
                       63 = 567;       64 = 838; 66 = 93
```

Therefore compacted-56 is valid only for the cost-terminal subset, not for the full final `hterm` certificate universe.  A compacted final format must support up to at least 66 objects, or use fixed89 slots first.

## Internal cursor and OMA-DAG sharing audit

The original generator orders edges as `lev -> candidate size -> candidate index -> parent scan lane`; each `scanpos` is the active-parent ordinal inside one candidate scan batch.  There are 25,168 candidate batches.  This ordering is structurally suited to bitplane scan chunks and to DAG references addressed by definition-event coordinates rather than raw child IDs.

Internal reference target sharing:

```
identity refs      214,716 -> 187,418 distinct targets
nonidentity refs 1,093,224 -> 512,199 distinct targets
union refs       1,307,940 -> 586,235 distinct targets
reference indegree mean/p50/p90/p99/max: 2.231 / 1 / 4 / 11 / 1286
```

Definition-event cursor locality:

```
type1 batchdelta mean75.5  p50/90/99/max = 64/159/219/509
type2 batchdelta mean86.2  p50/90/99/max = 50/212/461/1286
type2 same-scanpos fast path: 652,050 / 1,093,224 = 59.6%
mean abs scanpos-delta bits: type1 13.96, type2 5.30
```

Thus target hints are semantically eliminable: a reference only needs a certified definition theorem/coordinate plus row-equality under the stated permutation.  A `(batchdelta, scanpos)` cursor is not always shorter than a compact internal child index, but it is topologically aligned with scan-batch proofs.  Do not store both in the final artifact.

Internal-only witness payload is small: maximum natural candidate scan row about 12,486 binary payload bytes (about 24,972 hex chars), total optimistic witness payload about 6.78MB binary / 13.56MB hex.  The 512KiB leaf cap is therefore not the principal internal-reference bottleneck after terminal direct coloring.

OMA sharing consequence: scan leaves should own candidate-batch coverage, while every type0 definition is a canonical DAG vertex.  References must point to those vertices/theorem constants rather than inline-copying child scan proofs.  The 2-4-way OMA partition algebra only composes coverage; it should not define ownership of shared child certificates.

## Canonical 20-permutation terminal coverage recount

Independent canonical-representative clone statistics reported by the kernel session:

```
cost>=22 states:                    6,109,290
  first3 ok                         6,039,514 (98.8586%)
  all20 ok                          6,109,182
  hard20                                108

final hterm support-targets:        7,157,240
  first3 ok                         7,031,529 (98.2426%)
  all20 ok                          7,156,921
  hard20                                319
```

Therefore `directGreedyOK3`/first3-only cannot be the full production interface: it misses 125,711 final-hterm states, of which 125,392 are solved by permutations 3–19.  The earlier 379 count is edge/labeled statistics, not canonical final-hterm statistics.  Production should certify canonical representative rows directly under the final hterm trigger, with a 20-permutation replay or permutation hint, leaving only 319 exact-hard states.

Compression implication: because terminal validation is invariant under producer choice, states can be grouped by first successful permutation index.  Within each group the permutation is fixed, so lane-dependent permutation muxing is unnecessary; pi0–2 cover 98.24%, and the entire pi3–19 tail is only about 31 full 4096-lane batches.  If only large-block colors are stored in fixed-11 slots, payload is 44 bits/state plus negligible batch permutation metadata; per-state 5-bit permutation indices are unnecessary under grouping.  This modular route is much smaller than explicit fixed89/compact66 object colors, but its validation must correctly account for the fixed vertex permutation.

Correction to the compression implication above: the frozen `GreedyTerminalCompute` producer recovered from the parent session is ordinary sequential greedy graph coloring (`firstClear7` for large blocks, `firstClear13` for pairs), not modular `(x+y)%13` coloring.  Vertex permutations are only search-order heuristics.  Therefore the 44-bit modular-compression sketch does **not** apply to the currently frozen producer unless the producer is deliberately changed and all success rates are recomputed.  Terminal production must instead use explicit color replay/storage or a bitplane replay of the sequential greedy algorithm.  The exact-K/no-duplicate-padding conclusion remains valid.

## Post-trim cost rebalance and completability contract

The terminal/internal cut changes the reference-cost calculus.  Type0 definitions are semantically cheap: their child row list is only a sorted representation of the labeled insertion, and unordered row-set semantics makes that equality identity-trivial.  Type1 references need unordered equality but no vertex permutation.  Only 1,093,224 internal type2 references need nonidentity permutation validation.  Even a scalar replay upper bound near 1ms/edge is about 18 CPU-minutes, so fixed-permutation bitplane clustering is an optimization rather than a hard prerequisite.  A hybrid scalar long-tail/bitplane high-frequency design is reasonable.

Target IDs/cursors are generation-time DAG sharing indices, not semantic witness lower bounds.  In a Lean theorem-DAG artifact the child theorem reference can be embedded directly in proof terms.  The unavoidable semantic work is the family equality under the permutation, not the child lookup itself.

The new completable-scan contract further narrows no-omission coverage: only completable insertions need scan transitions, and cost22/23 states with support below 12 are provably non-completable dead branches.  They need neither terminal certificates nor outgoing reference replay.  This does not remove the separate requirement to cover cost<22/support>=12 final-hterm states.

## Completable-aware reachability bridge

A local independent module `SICompletableReach.lean` now closes the dead-branch integration gap, compiling rc0 with only `propext`, `Classical.choice`, and `Quot.sound`.  Its transition contract is:

```
SigGood sikey (states i) B ->
CompletableDense (insert B (states i)) ->
exists j pi, states j = img pi (insert B (states i))
```

and it concludes representative reachability for every completable family, hence every dense target.  This is stronger operationally than the merely endpoint-weakened bridge recovered from the parent session: edge coverage itself may omit non-completable/dead insertions.  The proof strengthens the deletion-path scan predicate to `SigGood ∧ CompletableDense` and uses permutation invariance of completability.

`SIFinalReductionCompletable.lean` additionally connects that contract directly to `FiniteDenseH4`, rc0/official axioms.  Its scan hypothesis is completability-aware and its terminal hypothesis remains the exact `6<=K<=11 ∧ support>=12` trigger.  This is currently the cleanest end-to-end reduction interface for production.

The executable scan predicate is now exactly bridged both ways:
`SIScanInsertionOK R x ↔ SigGood sikey R x`, rc0/official axioms.  A production-facing theorem `finiteDenseH4_of_scanInsertionOK_completable_coverage` therefore accepts coverage in the executable form `fresh + Legal + SizeDominates + TiedPass`, with `CompletableDense` as the only dead-branch filter.  This is the clean current final certificate contract.

`SIFinalReductionPartition.lean` is the current end-to-end OMA tree interface, rc0/official axioms.  It defines `ProductionAccepted = executable scan acceptance ∧ CompletableDense`, partitions that predicate over `(parent,candidate)`, and uses `CatalogCertified states F := exists i, states i = F` so reference leaves share child theorem vertices instead of copying DAG branches.  Binary/quaternary OMA nodes only compose coverage; scan leaves own the chunk proofs.
