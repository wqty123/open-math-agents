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

## Module-owner deconfliction and end-to-end integration

The production module chain must freeze exactly one owner for each shared constant:

```
E19m.Sat:                    img
E19m.ReferenceCertCore:      CertOrbitStream
E19m.MaskPermutationCore:    posEquiv
```

The handoff copies now implement that ownership.  `Sat.lean` no longer imports `ReferenceCertCore`; `ReferenceCertCore` imports `Sat` and does not redefine `img`; `Bridge` imports `MaskPermutationCore` and does not redefine `posEquiv`.  The chain through `ReferenceEdgeTransport`, `SIScanStepInterface`, `ScanStepPartitionCore`, and `SIFinalReductionPartition` was recompiled locally rc0 after the change.

## Internal-reference identity-count correction

The correct raw52 identity packing in the authoritative stream is `0x000cba9876543210` when low nibbles correspond to vertex order `0..12`.  A corrected uint64 shift audit gives:

```
internal refs total       1,307,940
identity refs               214,716  (16.42%)
nonidentity refs          1,093,224
```

The alternative nibble order `0x0000123456789abc` occurs zero times.  Thus identity is a minority fast path; internal reference validation is dominated by nonidentity permutations, but the exact count remains `214,716`, not `202,993`, under the cost<22 terminal/internal split.

Permutation repetition is substantial despite 102,188 distinct internal reference permutations:

```
top10 permutations     563,804 refs  (43.11%)
top100                 777,749       (59.46%)
top1000                982,771       (75.14%)
top10000             1,149,791       (87.91%)
singleton permutations  57,652 distinct
```

This supports a hybrid high-frequency permutation-cluster path plus scalar/direct long tail, rather than either extreme alone.

## Bitplane-window shift audit and negative verdict as main path

A local `ReferenceWindowShiftCore.lean` prototype compiles rc0/official axioms.  It proves that fixed-shift bitplane equality has exact row-family semantics: if

```
childRows[i][x] &&& active = (stateRows[i][x] <<< d) &&& active
```

then at an active lane with `d<=lane`, `familyAt child lane = familyAt state (lane-d)`.  Masking the child side is essential; otherwise the same child planes cannot be reused across multiple sparse delta groups.

Width4096/K11 benchmark (`decide +kernel`, random sparse planes, source about283–346KB):

```
G1   1.98s / 1.65GB
G5   2.56s / 1.76GB
G10  3.54s / 1.89GB
G20  5.23s / 2.16GB
G50 10.65s / 2.93GB
```

The arithmetic is therefore affordable per distinct shift, but the positional discipline is strict.  Plane positions must be a unified absolute ordinal for both definitions and references.  Compacting only reference lanes destroys `lane-d` alignment.  Uniformly filtering to internal edge events is valid only if distances are also measured in that filtered ordinal.

The decisive exact internal-ordinal histogram reported independently by the kernel session is unfavorable:

```
distinct deltas:       461,579 / 1,307,940 refs
delta mean:            198,566
p50/p90/p99/max:        73,828 / 598,764 / 909,101 / 1,061,728
share d<4096:             18.50%
share d<16384:            32.56%
share d<65536:            48.27%
4096-position windows:     598
distinct delta/window mean/p50/max: 1627.5 / 1384 / 3958
```

Since each 4096-position window contains only about2188 references on average, most references have almost unique shifts.  Uniform-shift window compression is therefore not a viable main reference-equality path without a new two-dimensional coordinate design or a scan-order redesign.  It remains useful only as a short-distance/high-frequency special case.  The main internal-reference path should stay direct cursor/canonical-child theorem references plus permutation replay.

## Terminal explicit-color validator cost reversal

Kernel benchmarking of the sparse-type fixed89 explicit-color validator at width4096:

```
sparse-type fast validator: 3.35s / 936MB / source461KB
generic pairwise:           8.44s / 2.05GB
```

This is about0.82ms CPU/state, or roughly1.63 CPU-hour for7.16m final-hterm targets.  It is comparable to or cheaper than greedy replay alone and avoids trusting/reflection of the search procedure.  Current production preference should therefore be explicit fixed89/compact66 colors with sparse-type bitplane validation; deterministic greedy replay is a payload-compression backup, not the main path.  Remaining terminal work is lane-wise soundness reflection and exact active-pair/object-order derivation.

## Raw52 permutation orientation and pos65 transcoding

The authoritative edge stream stores reference permutations as thirteen 4-bit labels with the low nibble assigned to vertex 0:

```
mp[x] = (raw52 >>> (4*x)) & 15
representative = img mpForward labeledChild
```

This is not the five-bit `pos` packing used by `MaskPermutationCore`; raw52 bits cannot be passed directly as `pos w i`.  A safe production choice is to transcode to pos65 or to define a separately audited four-bit core.  The first real nonidentity stream reference is:

```
edge1 pid0 cid1 cand=0xb raw52=0xcba9876542310
mp=[0,1,3,2,4,5,6,7,8,9,10,11,12]
labeled child [0xb] -> forward image [0x7] == canonical target
transcoded pos65 = 0xc5a928398a410c20
```

`ReferenceRaw52FormatAudit.lean` verifies this example in Lean rc0/official axioms: raw positions, transcoded positions, `permOK`, `applyMaskPos`, and the forward decoded-row equality.  It is the minimal orientation regression spot.  Bitplane row permutation is contravariant, so any `permutePlanesPos` module must explicitly state whether it applies the forward permutation or its inverse and calibrate against this example.

`UnorderedFamilyImageBridge.lean` now also contains `familyAt_eq_img_of_rowwise`, rc0/official axioms.  Rowwise exact permutation transport is sufficient for references and needs no row sorting, duplicate-freeness, or active-row side condition; row index itself is the alignment.  Validity/nonzeroness of rows remains the scan/row-binding layer's obligation.

## Final-hterm terminal production benchmark

The frozen-greedy, final-hterm stratified width4096 explicit-color leaf benchmark reported by kernel is:

```
BPTermFinalStratifiedK4096 rc0 5.37s / 1.075GB / source437,320B
about1.31ms CPU/state, about2.61 CPU-hour for 7.16m targets
rows hex   117,184 chars (26/143 planes zero)
colors hex 313,609 chars (43/356 planes zero)
```

Terminal validation does not need permutation metadata; portfolio/permutation indices are producer-only and should not enter the semantic certificate.  The hard319 residue still needs separate exact/SAT/hint artifacts.

Width scaling is nearly flat in kernel cost:

```
K256   4.76s / 1.027GB /  30,221B
K1024  4.75s / 1.050GB / 109,137B
K4096  5.37s / 1.075GB / 437,320B
K8192  6.06s / 1.113GB / 878,664B (duplicated-width probe)
```

Thus small leaves are very wasteful.  If homogeneous grouping or color compression can bring width8192 under the leaf cap, terminal CPU may halve.  Colors-only width8192 still appears above the cap before rows sharing, so grouping/compression is necessary.  Row payload sharing with catalog modules would help significantly, but whether that is legal depends on the unresolved OMA generated-import/target-module rule.

## OMA lint consequence for DAG sharing

The strict lint constraint reported by the main session—proof/reduction files import only the target module plus Mathlib, with no shared custom imports—means `SIFinalReductionPartition` is currently a mathematical blueprint, not a lint-compliant artifact shape.  Cross-file scan/definition theorem sharing is impossible unless generated catalog/interface modules count as the target module or generated imports are allowed.  Otherwise the practical choices are a few very large self-contained proof files or massive proof duplication.  This rule may dominate all cursor/DAG compression design and must be resolved before freezing shard layout.

## Completable-pruned internal DAG changes reference architecture

The main session reported exact backward-completability pruning over the internal catalog:

```
internal states:       523,115 / 1,147,086
internal edges:      1,275,362 / 2,455,025
definition edges:      523,114 (= good states minus root)
reference edges:       752,248 / 1,307,940
identity refs:         172,160 / 752,248 = 22.9%
terminal good edges:10,110,033 / 10,209,743
```

Thus only about580,088 internal nonidentity references remain.  Even a conservative scalar replay cost near1ms/edge is minute-order rather than hour-order.  Entropy estimates reported for the filtered stream (`target` about17.85 bits/ref, ordinal delta about17.80) leave little room for cursor compression relative to the roughly19-bit state index.  Direct canonical-child theorem references are therefore the preferred reference architecture; permutation clustering/bitplane windows are optional local optimizations, not critical path.

The files themselves were written in the parent session VM and are not visible in this child VM even after being moved under `/home/ubuntu`; independent byte-level audit still requires attachments or a handoff-branch copy.

## Terminal production edge-type counts

Independent reconstruction from `/tmp/sicm0001_edges.bin` gives:

```
all hterm-child edges:       12,386,393
  type0/type1/type2           7,157,240 / 1,584,783 / 3,644,370

costterminal subset:         10,110,033
  type0/type1/type2           6,059,617 / 1,378,436 / 2,671,980
  refs total                  4,050,416

final-only(cost<22) subset:   2,276,360
  type0/type1/type2           1,097,623 / 206,347 / 972,390
```

The costterminal total exactly matches the reported terminal-good edge count.  Canonical finaltarget type0 definition count is exactly7,157,240, confirming that per-state terminal coloring is the correct coverage unit.  Terminal reference transport should be budgeted as about1.378m trivial identity refs plus2.672m nonidentity refs, not as terminal coloring repeated per edge.

## hard319 exact fallback closed at producer level

A local C++ reconstruction of the frozen 20-permutation ordinary greedy producer exactly reproduced the canonical final-hterm census in 11.6s on 8 cores:

```
first3/all20/hard = 7,031,529 / 7,156,921 / 319
```

The per-permutation histogram also matched the kernel session exactly.  All319 hard canonical states were exported and solved with CP-SAT exact13-coloring:

```
319/319 solved
wall 2.67s on 8 cores
max single solve 0.107s
objects range 55..66
```

The resulting colorings were converted to the same fixed89 format as greedy winners (`slots0..10` original sorted large rows, `slots11..88` lex pair slots, inactive slots zero), independently rechecked pairwise, compressed to14KB xz, and sent to the kernel session.  Producer-side terminal coverage is therefore complete: greedy winners plus exact319 fallback.  Remaining terminal risk is kernel reflection/binding, not producer coverage.

## Terminal validator reflection status and zero-row binding hazard

Kernel's `TerminalBPValidateCore.lean` was locally compiled rc0.  Its key large-large, large-pair, pair-pair, and pair-active theorems depend only on `[propext, Quot.sound]`.  No logical flaw was found in the three conflict inversions themselves.  Two lint warnings remain (one unreachable `omega`, one unused simp argument).

The independent audit identified three production-integration requirements:

1. `rowAt/colorAt/planeAt` use `getD` defaults, so malformed/missing rows or colors silently become empty rows or color0.  The generated artifact's fixed shape must be explicitly enforced or recorded in the binding theorem.
2. `bn full x = full XOR x` is a finite-width complement only if input planes have no stray bits outside the width mask.  Width boundedness must be guaranteed statically or enforced in the validator.
3. Fixed11 zero-padded rows cannot be passed through unfiltered `familyAt`: padding rows decode to `∅` and would incorrectly add the empty line to the lane family.

A new local `TerminalRowPlaneBinding.lean` compiles rc0/official axioms and defines `activeFamilyAt`, proving that bitwise row matching reflects to the decoded row family after filtering/erasing empty rows.  A second independent `TerminalDerivedActiveReflection.lean` also compiles rc0/official axioms and proves the lane-level derived-active equivalence: active iff no large row contains both endpoints.  Since kernel's production validator already owns the same pair-active theorem, it should remain the canonical implementation; the independent module is a cross-check/adapter only.

Current terminal correctness-first route is therefore:

```
canonical final-hterm state, once per state:
 fixed89 rows/colors, derived active, no act payload, no permutation metadata
 width4096 leaf, production-mix benchmark 4.26s/928MB/source437,461B
 exact319 fallback in the same fixed89 format
```

Remaining critical terminal work is object-slot/order mapping into `completeBlocks`, fixed shape/width binding, and final Finset proper-coloring reflection.

## Reflection-shaped validator frozen baseline and full payload estimate

Kernel benchmarked the exact `TerminalBPValidateCore` production-shaped validator (`foldOr/conflictPlanes`, derived act, xor color equality, bad-color planes) on the stratified finaltarget/frozen-greedy width4096 mix:

```
BPTermProductionShapeK4096 rc0 4.18s / 894MB / source438,058B
about1.02ms CPU/state; about2.03 CPU-hour for7.157m finaltarget states
```

Thus the reflection-friendly shape carries no kernel penalty and should be the frozen terminal validator.  Full payload estimates using `(K,objects)` homogeneous batches and frozen fixed89 colors for all7,156,921 greedy-success states (hard319 separate) are:

```
width4096: 1758 batches, 43,847 padding lanes (0.61%),
           685,649,951 row/color hex chars, mean390,017 per leaf
width8192:  885 batches, 92,999 padding lanes (1.30%),
           694,061,817 row/color hex chars, mean784,251 per leaf
```

Width8192 is therefore closed as a mainline option.  Rows contribute about305MB hex of the width4096 payload versus about381MB colors-only; whether terminal leaves may reference shared catalog row modules is consequently a first-order architecture decision, not just an optimization.

`TerminalPairSlotAlignment.lean` compiles rc0 with no axioms for four alignment facts: `TerminalBP.pairIndicesX` is definitionally `E19Split.pairIndicesX`, the13-vertex pair list has length78, all entries are ordered/bounded, and it has no duplicates.  This fixes the fixed89 `11+p` slot order.  The reflection should preferably construct colors directly by pair endpoint rather than depend on active-pair subsequence extraction.

## Scan state-major completeness, active-row invariant, and parent-segment compression

Independent audit of the frozen uniform scan interface found the critical no-omission direction already present in the latest `BitplaneTakeScanBridge`: `LaneInput.takePlane_true_of_scanInsertionOK` proves semantic `ScanInsertionOK ⇒` reflected take-plane bit true, under the same aligned base/max/argmax and pair-list soundness inputs.  Therefore a state-major leaf that validates full `TAKE`/`E` plane equality covers both accepted and rejected candidates: the forward derived-take theorem reflects accepted bits into `ScanInsertionOK`, while the reverse theorem excludes semantic insertions for rejected bits.  This is the correct production unit; it is not enough to validate accepted edges only.

The derived-uniform triple theorem removes trusted cost, nonmembership, size dominance, size range, and legality witnesses for uniform pure-triple states (`K≤10`, all active rows card3), but it is not hypothesis-free.  Certificate-facing inputs remain `huniform`, `hfull`, `hpairs`, and `htake`; the first two must be generated once per state from exact active rows and derived max/base validation, while pair-list Complete+Sound should be static per candidate size.  Reverse adaptation should expose the forward proof's local `basecorrect` and tied-consistency facts as standalone lemmas.

A hard scan-format invariant follows: scan `LaneInput.lineVertexPlanes` must be exact active rows only.  Terminal fixed11 zero padding cannot be reused in scan lanes, because an empty padded row has cardinality0 and violates `huniform` for triple states.  Scan and terminal row layouts therefore need an explicit active-row adapter even when they share underlying scalar catalog rows.

The terminal parent-segment compression prototype was independently reconstructed from the exported scan stream.  The reconstructed generator produced the same character counts reported by the parent session:

```
BenchBitGreedyExpand32768.lean       137857 chars
BenchBitGreedyExpandProd32768...lean 139705 chars
reconstructed prod sha256 3c69f58be611c6429eb797703b936a84ca201501ce66d11ab29346ab6df0d004
```

The production expansion layer is mathematically simple but requires explicit shape invariants.  `spreadParent` broadcasts scalar parent-row bits over `[start,start+len)`; `expandParentsGo` overlays disjoint segments.  A generic lane-wise theorem needs uniqueness/coverage of the segment containing each lane.  Because implementation uses `zipWith`, malformed short parent row lists could silently truncate rows; production reflection must enforce fixed parent row count and13 vertex planes.  Row order can remain a construction detail because the semantic target is the active row Finset, but exact active row count/no duplicates and candidate freshness remain necessary.

OMA lint source audit confirms that large proof whitelist is per-problem and capped at4096KiB, but its wording requires the proof's “smallest known/form” to exceed512KiB.  Since terminal width4096 is already about438KB and scan286 width4096 at534,049B exceeds the cap by only about9.5KB, large widths are performance optimizations rather than logical necessity.  A no-whitelist baseline should remain available with slightly narrower scan leaves or small payload compression; width16384 terminal and width32768 scan are optional accelerations if an Erdos19 whitelist is approved.

## Self-contained internal stream reconstruction and reference replay verdict

The authoritative expanded stream `/tmp/sicm0001_edges.bin` is self-sufficient for reconstructing the canonical internal catalog.  Parsing definition edges in stream order (`pid@0,cid@4,cand@8,flag@10,unused@11..15,raw52@16..23`) reconstructs all7,256,375 non-root states with `baddef0/badparent0`, and the reconstructed cost histogram exactly matches the independently exported `dvfec_edges.bin` histogram.  Backward completability using only terminal edges into cost22/23 dense-support states reproduces the corrected kernel totals exactly:

```
internal states              1,147,086
internal edges               2,455,025 = def1,147,085 + ref1,307,940
terminal edges              10,209,743; terminal-good10,110,033
good internal states           523,115
good internal edges          1,275,362 = def523,114 + ref752,248
```

The same self-contained reconstruction gives filtered reference identity/nonidentity `200,835/551,413` (26.70% identity), not the earlier172,160 figure.  Kernel independently confirmed the200,835 figure.  Generated flags in sicm internal-id order have sha256 `682b5d812daac3bd5e0a65b5968065b952d332ef2bbfeeb5107a8b034a8ee5b6`; the independent reproducer is `analyze_sicm_selfcontained.cpp` in the handoff attachments.

Self-contained reference-edge replay is mathematically sound only as a leaf-local equality mechanism, not as a replacement for finite catalog replay.  The final reduction requires a restricted finite/state catalog; if arbitrary families are allowed as catalog states, scan closure becomes trivial and terminal obligations are no longer reduced.  Canonical sorted rows are nevertheless sufficient as state identity: strict sortedness plus unordered row-family equality implies exact list equality, so repeated target rows in separate leaves denote the same Lean object without a trusted lookup.

Scan/cursor linkage can be entirely untrusted.  State-major scan leaves should reflect candidate bits into semantic `SIScanInsertionOK`; a reference-edge proof then uses cursor metadata only to locate the correct leaf/bit.  A wrong cursor makes proof checking fail but is not a soundness assumption.  Candidate-major scan-stream order likewise does not need to be topologically monotone: since target IDs always increase, catalog/replay assembly may reorder edge certificates by target/topological order while leaving scan order only a compression convention.

Payload estimates for filtered internal edges, using transposed13-plane row bitplanes and ignoring list syntax/padding, are:

```
reference parent+target rows  13,556,484 row-instances ≈44.06MB hex
definition parent+target rows  9,685,600 row-instances ≈31.48MB hex
combined internal edge rows                           ≈75.5MB hex
```

Thus full self-contained rows are a feasible fallback but not a substitute for compressed catalog replay.  Reference equality arithmetic is already cheap; the architectural priority remains canonical finite catalog representation, untrusted scan cursors, and row-data sharing across scan/reference/terminal leaves.


## Fixed-width parent-segment adapter and OMA reduction sharing rule

Independent audit of kernel `ParentSegmentProdAdapter.lean` found the bit-level and Finset-level expansion theorem sound, but explicitly K10-only: nine parent rows plus candidate, rather than the fixed11 row layout required for all terminal K6–11 states.  A generalized copy `ParentSegmentProdAdapter11.lean` was produced and independently compiled rc0 with no warnings.  It uses ten scalar parent slots plus candidate (exactly the fixed11 terminal row slots), and adds `rowFamily11_expandedRows_eraseEmpty_eq_insert_candidate`: zero scalar masks may pad smaller parent cardinalities and are erased from the semantic row family, while the candidate must be nonempty.  Its sha256 is `31506dd74f8b48598d6c0a55e84bfdfe5f83e5b19fdf634d0189d4cac3799655`.  The remaining obligations are leaf segment coverage, edge/catalog binding of parent masks, and candidate/scan linkage.

A second read of `tools/lint.py` sharpens the OMA sharing conclusion.  Reduction files may declare only `H1..H4` definitions and lemmas; auxiliary `def/abbrev/structure/inductive/instance` declarations are forbidden, and each H proposition is capped at2000 characters.  Therefore reductions cannot host shared bitplane computation libraries or data-table predicates.  However H propositions may themselves be implications, so scan coverage can still be shared logically: sibling hypotheses prove scan chunks, while a small assembly hypothesis has type `ScanA → ScanB → TerminalEvidence → Target`.  The parent reduction applies it to the sibling proofs.  Thus scan sharing is possible at the semantic-proposition level without importing proof modules or building a DAG reference mechanism; what cannot be shared is the underlying validator/catalog data, which must either be compressed or duplicated inside leaf proofs.


## OMA step-proof cap correction and terminal parent compression

A further exact reading of `tools/lint.py` shows that `large_proofs.txt` is applied only when `ftype == "proof"`.  Reduction leaves have `ftype == "step"`, so a step id listed in `large_proofs.txt` would still be limited to 524,288 bytes.  Thus the width16384/32768 large-leaf architecture is not currently legal merely by whitelisting; it requires an owner-side lint-rule change.  The known reflection-shaped terminal width4096 artifact at 438,058 bytes is within the current cap.  Parent-segment compression changes the terminal calculus much more than lane-width scaling: kernel's width65536 replay+fixed89-validation prototype source was 283,093 bytes, already below the step cap, although memory was about4.79GiB.

Independent reconstruction of the authoritative expanded stream gives exact terminal parent-locality data for the10,110,033 cost-terminal edges.  In original candidate-major stream order there are10,109,995 parent runs (mean length essentially1), so parent-segment compression is impossible without reordering.  Sorting lanes by parent yields513,709 runs, mean length19.68 (p50/90/99/max=13/51/76/160).  Sorting by `(parent,permutation)` yields2,260,350 runs, mean length4.47.  Since terminal coloring is existential and invariant under vertex permutation, producer/search permutations should be transported back to the original labelled child rather than used to fragment parent rows; unpermuted parent-only packing is therefore the correct compression target.  Definition-only canonical terminal targets number6,059,617 and have467,828 parent runs after sorting (mean12.95).  Terminal child cardinality distribution is K6=12,600, K7=78,820, K8=446,022, K10=3,886,528, K11=5,686,063; there are no K9 terminal targets.  Corresponding parent cardinalities are K5,K6,K7,K9,K10, so ten parent row slots suffice.


## Mixed-size scan rule and reference row compression

The owner exporter `export_dvfec_edges.cpp` confirms the exact mixed-size scan rule: if the candidate is smaller than the maximum existing row size it is rejected; if it is strictly larger it passes after legality; only for equal maximum size does the intersection-count comparison run, and that comparison is restricted to rows of the same cardinality as the candidate.  The independent Lean module `SIScanStrictLarger.lean` now proves the semantic strict-larger half with no `sorry`: freshness plus legality plus `∀ m ∈ R, m.card < x.card` implies `SIScanInsertionOK R x`.  Consequently strict-larger scan planes need legality only; count/mb/argmax planes are tied-equal-size-only and must never be computed over smaller rows.

For the752,248 filtered internal reference edges, exact self-contained parent+target rows total13,556,484 row-instances.  Sorting lanes by parent gives65,704 runs (mean11.45, p50/90/99/max=8/23/51/374) and reduces row-instances to7,733,013, because parent rows are shared but target rows still repeat7,154,366 times.  Sorting by target is worse overall:309,434 runs, mean2.43, compressed rows9,406,705.  Packing by `(parent,permutation)` fragments to426,050 runs and mean length only1.77; permutation should remain lane metadata/bitplane machinery, not a parent-row segment key.  The unique-side lower bound is3,583,234 row-instances (unique parent rows578,647 plus unique target rows3,004,587), versus13,556,484 self-contained.  Thus target/catalog sharing is the dominant compression problem, and one-dimensional lane ordering cannot simultaneously compress parent and target repetition.


## Self-contained terminal object reflection audit

Kernel's `TerminalSelfContainedTemplate.lean` (sha256 `2bf228c5dcf5bab2b890e39171d7f85e85ef6ccd0160b2c227577b8ea1faeddd`) independently compiled rc0, but had three warnings.  The cleaned audit copy `TerminalSelfContainedTemplate_audit.lean` (sha256 `1903e60b6b7238a4222da0925660c00b3a50bc3750d2524818244360adb2264b`) compiles warning-free in5.63s/RSS6.88GB and `terminalCertificateColoring_of_valid89pair_rowFamily` has only `[propext, Classical.choice, Quot.sound]`.  This confirms both the object-level lane-wise reflection theorem and the heavy memory cost of a single full `import Mathlib` semantic environment.

`ExpansionObjectBridge.lean` was then compiled against that cleaned template and `ParentSegmentProdAdapter11.lean`; it also compiled rc0 with clean axioms.  Its end-to-end theorem `terminalCertificateColoring_of_expandedRows_segment` goes from `valid89pair` on fixed11 expanded row planes, through unique parent-segment coverage, to `TerminalCertificateColoring` of the unordered parent-row family plus candidate.  Remaining production obligations are lane/candidate edge binding, active-row large-cardinality evidence, coverage of all lane positions, and producer/search permutation transport where used.


## Derived uniform scan reverse adapter

`BitplaneDerivedUniformTake.lean` was recovered from the kernel session attachment index and independently audited textually.  The forward theorem is structurally sound but still requires certificate-facing uniformity/full-cover/pair completeness/take-bit premises; production `LaneInput` must therefore contain active rows only, never fixed11 zero padding.  The cost-free specialization correctly covers scan-relevant pure-triple states with at most ten rows, while K11 pure-triple candidates are statically cost-rejected.

A reverse adapter `BitplaneDerivedUniformTakeReverse.lean` has been drafted.  It shows that semantic `ScanInsertionOK` forces the computed derived take-plane bit, so production scan certificates need not store trusted expected output planes.  It cannot yet be compiled locally because the owner dependency chain `BitplaneDerivedUniformScan/Base/Max` and `BitplaneCount4/Compare4` is still absent.


## Fixed-width state-key canonical identity bridge

A zero-import pure `Nat/List` prototype `StateKeyCore.lean` proves fixed11×13-bit base-8192 key decoding and injectivity:

```
activeRowsOfKey_encodeState
encodeState_injective
```

with axioms only `[propext, Quot.sound]`.  `StateKeyFamilyReflection.lean` then proves

```
encodeState_eq_iff_keyFamily_eq
```

so, for strictly sorted nonzero 13-bit active rows of length at most eleven, key equality is exactly equivalent to equality of the unordered decoded row family.  Its axioms are the normal `[propext, Classical.choice, Quot.sound]`.

This key is a compact cross-step identity/witness, not a replacement for scan lane row-bitplanes: scan lanes are distinct states, so per-lane keys would not compress row-plane input.  It should instead let scan leaves expose exact canonical state identity to reference/terminal/reduction steps without putting row lists in theorem statements.  Kernel run-compression measurements independently show direct row planes remain the production terminal baseline; generic segment expansion is not a free compression mechanism.


## Dependency-agnostic state-key fix and active reference filtering

Kernel independently found that the first `StateKeyFamilyReflection.lean` depended on which local implementation of `setEqB` was present (bitset equality versus list containment).  This is a concrete dependency/hash-binding hazard.  `StateKeyFamilyReflection_fixed.lean` now avoids `setEqB` entirely and proves sorted-list equality directly from `List.toFinset` equality.  It compiles rc0 locally with clean axioms; sha256 `348646d7c61139f000b77d67e88d77d7082f387da808f4a03942077999a2fcc5`.

`ReferenceLaneCoverageActiveBridge.lean` adds the production-needed active-row interface:

```
activeFamilyAt lines lane = (familyAt lines lane).erase ∅
active_reference_family_eq_of_coverage_planes
```

It compiles rc0 with axioms `[propext, Classical.choice, Quot.sound]`.  This removes zero-padding rows before entering family semantics, avoiding the fixed11 empty-row soundness gap while still allowing padded bitplane inputs.

Kernel lane-varying permutation measurements (width4096 mixed nonidentity reference shard299KB/1.75s/0.84GB) indicate that lane-varying permutation mux should be the reference mainline candidate; permutation clustering is only an optimization.  Orientation reoptimization cannot eliminate permutations because at least about48.5% of filtered references remain nonidentity even after making each target's largest permutation class identity.


## Lane-bitplane canonical state-key reflection

`PlaneRowKeyReflection.lean` closes the lane-level identity bridge:

```
gatherPlaneMask
decode_gatherPlaneMask
keyFamily_activeRowMasksAt_eq_activeFamilyAt
laneStateKey_eq_iff_activeFamilyAt_eq
```

It compiles rc0 and the final theorems have only `[propext, Classical.choice, Quot.sound]`.  Given row bitplanes at two lanes, canonical sortedness of the gathered nonzero row masks makes fixed-width key equality exactly equivalent to equality of the active unordered row families.  This is the missing lightweight interface for exposing scan/reference/terminal state identity without placing row lists in theorem statements.  Zero padding is erased before family semantics, consistent with the active reference bridge.

Kernel's terminal deduplication audit is independently consistent with the self-contained reconstruction: exactly6,059,617 distinct terminal-good states versus10,110,033 good terminal edges, a precise40.1% lane reduction if production is target-state/canonical-definition-only.  Kernel's full-Mathlib import measurement also changes production leaf economics: each official step pays several seconds and about7GB fixed semantic-environment cost, so multiple independent bitplane blocks should be packed per step file subject to the512KiB cap rather than using one small-width block per file.


Addendum: `familyOfStateKey_laneStateKey` has now been added.  It proves that decoding the extracted lane key returns exactly the lane active family and, importantly, does **not** require sortedness because fixed-width encoding preserves row-slot order.  Sortedness is only needed for canonical cross-artifact key equality/completeness, not for soundly decoding a key produced from the same row ordering.


## Reference-key CertOrbit bridge

`ReferenceKeyCertBridge.lean` closes the generic reference/catalog interface:

```
KeyCertified key F := F = familyOfStateKey key
certOrbitStream_of_active_reference_key
```

It compiles rc0 with clean axioms.  Given active coverage-plane validation, permutation-plane correctness, and the sole cursor binding `key = laneStateKey out lane`, it produces `CertOrbitStream (KeyCertified key)` for the active input family.  No row sorting is needed in this theorem because the fixed-width key preserves the row-slot ordering used by the artifact.  Canonical sortedness remains necessary only when independently produced artifacts must agree on a canonical key for the same unordered family.

## 2026-12-12 primitive OMA terminal surface and permutation bridge

Independent Lean validation confirms the kernel's revised OMA-surface architecture.  `PrimitiveTerminalSurface.lean` defines a 464-character primitive universal terminal-coloring proposition using only `Finset`/`Fin`/`Nat` vocabulary and proves `finiteDenseH4_of_validTargetColoring` rc0 with clean axioms.  Instantiating the existing scan-aware final reduction with the subtype of valid big-line families makes scan closure logically trivial: semantic completability already implies validity of the inserted child.  Therefore scan/catalog/reference artifacts are internal compression evidence, not reduction-surface mathematical facts.

The primitive proposition is:

```lean
∀ W : Finset (Finset (Fin 13)),
  valid-linear-cost W → dense-target-dimensions W → terminal-coloring-exists W
```

where validity, dimensions, and coloring are fully expanded in the file.  This does not lower the terminal payload: the corrected target universe is the full canonical dense-row set of exactly 7,157,240 states, including 1,097,623 states with cost at most 21.

`TerminalPermutedRowBridge.lean` closes the externally prepermuted terminal-row semantic transport gap at rc0 with clean axioms.  Its theorem `terminalCertificateColoring_activeFamilyAt_of_valid89pair_permuted_rows` converts fixed11 row bitplanes to the fixed89 list format, reflects `valid89pair` into terminal coloring of the permuted active row family, uses validated permutation planes plus bidirectional row coverage to identify that family with `img e` of the canonical input family, and transports the coloring back to the canonical family.  The large-row invariant is required only on canonical/input active rows; cardinality preservation under the validated permutation yields it for output rows.

`PrimitiveDenseCatalogClosure.lean` is retained as a comparison artifact showing that even a scan/terminal existential closure package can be written primitively, but the simpler universal terminal surface above supersedes it as the preferred OMA reduction interface.

Hashes:

```text
PrimitiveTerminalSurface.lean       1a60a65c75eb115bc7fa5066fd4a993c264a164e817134ca360393530c0b519e
TerminalPermutedRowBridge.lean      529e78aa7bdc356e1a5931e01ec43c6ca87f96ce7344caa88613aa93f4b3af5f
PrimitiveDenseCatalogClosure.lean   e4d2269828b1a553a0ffddfe04c11a951fadb81cf9a9d0c820ca01e34b51e9c5
```

Post-review correction: `ones` is now an explicit `Nat` binder in `TerminalPermutedRowBridge`; the theorem remains rc0 with clean axioms.

## 2026-12-12 count-aligned scan completeness, PDIGS reflection, and terminal completeBlocks endpoint

`ScanCountAlignment.lean` independently validates the count-alignment scan completeness architecture at rc0 with clean axioms.  For each certified parent, if full-candidate scan shards determine `passCandidates`, state-major edge shards determine `edgeCandidates`, every edge insertion is scan-sound, and the pass count is at most the edge count, then the two finite sets are equal.  This gives the existing `BatchScanCertificate` lane closure directly.  It eliminates target-definition cursor/catalog lookup as a trusted obligation: reference and definition lanes can both be treated as permutation-equipped scan-edge membership witnesses.  Sortedness/no-duplicate ordering is only a producer performance hint, not a trusted mathematical premise, because the comparison is at `Finset` level.  Remaining production obligations are exact pass-count reflection, per-edge scan/insertion/permutation/child-validity soundness, count equality, and consistent candidate representation between scan and edge shards.

`PermutationDigitReflection.lean` independently validates lane-varying binary 4-bit permutation digits at rc0 with clean axioms.  It reflects range `<13` plus pairwise distinct digit validation into a lane-dependent `Fin 13 ≃ Fin 13`, proves the induced digit-to-constant-label equality planes are exactly that permutation, and instantiates the existing OR-of-AND permutation mux to obtain semantic image equality.  This indicates that 13-bit one-hot permutation input is unnecessary; only exact artifact formula/orientation adapters remain.

Kernel's terminal semantic chain is also source-audited.  `TerminalCompleteBlocksReflection.lean` correctly shows implicit pair blocks are eligible pair-like objects, so a terminal certificate coloring restricts to a proper coloring of `completeBlocks`.  `TerminalFixed89CompleteBlocksBridge.lean` binds fixed89 row planes to scalar canonical rows only through exact decoded active-family equality.  `TerminalPlanesCompleteBlocksBridge.lean` further adapts this to production-shaped `Fin11→Fin13→Nat` row planes.  No hidden row-order or zero-padding trust is needed: duplicates and slot order are absorbed by `toFinset`, while zero padding is filtered before mask-set comparison.  The remaining terminal production gaps are artifact adapter generation, active-row mask/count reflection, permutation transport, chunk assignment, and scan completeness.

Hashes:

```text
ScanCountAlignment.lean                    aa79fb24e81a9ae7f763e462ee7f3ddc2e76537fbd21f1769e8e3bdb377911ab
PermutationDigitReflection.lean            10b35729e9bdd749655bda8e1bc16bccda69bb5d27d4907611fa4d751093e743
TerminalCompleteBlocksReflection.lean      c8eb99cbd2bb3900c57e718f0bb2442c43be16fb9b9c7136126732bf4e833a8a
TerminalFixed89CompleteBlocksBridge.lean   20a41196318e6c3b7ab44149f5240074608005b2401a179f72ef82b46fd8a127
TerminalFixed89SingleRowEndToEnd.lean      5c7123717acb6f122490e96af7bdc5f99d5cd850b2a04ac277d4d08e2c9f9bcf
TerminalPlanesCompleteBlocksBridge.lean    1661d7ea311b768ee19c1a9442bd878e25eb89a914b27b5e0896fb26e0c3926e
```

### PDIGS orientation and permuted production terminal bridge

`PermutationDigitReflection.lean` was strengthened with definitional orientation checks: binary-digit mux planes are exactly `mappedLines inp (digitPermPlanes ...)`, and `permPlanesAt_digitPermPlanes` directly supplies the `PermPlanesAt` premise required by reference/terminal transport.  The orientation is canonical/input vertex to producer/output label; an artifact storing inverse digits must transpose or invert before use.  Coverage is not automatic from PDIGS, but can be derived from reflected mux/target row equality rather than trusted externally.

`TerminalPermutedPlanesCompleteBlocksBridge.lean` is the production-shaped complete bridge from externally permuted validated rows to a `completeBlocks` proper-coloring endpoint.  Source audit finds the mathematical direction correct.  One interface hygiene issue remains: `ones` is auto-bound rather than an explicit `Nat` binder and should be made explicit before freezing production interfaces.

Updated hash:

```text
PermutationDigitReflection.lean                    ff69e14ddaf363b42f9dff77ff878b9d9b43d943ac18ae6d13eb625393f020da
TerminalPermutedPlanesCompleteBlocksBridge.lean    79fed9ac88d3c04f576c88372f861769afdc1f5b50c1179e433c598741d2efab
```

### Min-encoding canonical terminal chunks and scalar-row metadata

`PrimitiveTerminalSurface.lean` now closes the canonical min-encoding chunk assembly at rc0 with clean axioms.  `HValidTargetColoringMinChunk` uses the primitive row-bitset encoding and a correctly parenthesized orbit-minimality premise.  `validTargetColoring_of_minChunkwise` proves that every valid target family has a minimum-encoding permutation representative, transfers size/linearity/cost/cardinality/support to that representative, applies the appropriate residue chunk, and transports terminal coloring back to the original family.  Thus terminal canonicalization is logically closed; remaining work is producer cost, residue assignment, and artifact permutation completeness.  The older non-invariant fingerprint interface remains only as a comparison artifact.

`TerminalPlanesLargeMetaBridge.lean` shows that scalar canonical metadata `largeBasicOK 13 large=true` implies the active plane-derived row family has no card-2 rows once `hrows` binds canonical masks to row planes.  This removes a separate bitplane size/cardinality reflection requirement.  Kernel also corrected `ones` to an explicit binder in `TerminalPermutedPlanesCompleteBlocksBridge.lean`.

Updated/new hashes:

```text
PrimitiveTerminalSurface.lean                e778fbf744ce732b6ad61d02ccc28669d6229ae7a72bbacecb8a78f3d38a482e
TerminalPlanesLargeMetaBridge.lean           5d5cf6c551269217433cd5a9670f59056fc8450a9b9c6b6e32310ddc15417f0f
```


