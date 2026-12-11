# Lowclique forward-enumeration completeness kernel audit (2026-12-11)

## Immediate positive result

`E19m/LowcliqueForwardReflection.lean` now compiles rc0 in about 7s / 6.8GB max RSS. Printed axioms are only `[propext, Classical.choice, Quot.sound]`; no `sorry`, `native_decide`, extra axioms, macros, or notation.

The file contributes a non-circular reflection skeleton:

1. `BuildPathFrom V C H`: an explicit insertion-order path whose every prefix satisfies viability `V`.
2. `forward_reach_of_buildPath`: if catalog states are closed under every legal viable insertion up to vertex permutation, then any `H` with such a path is hit up to permutation.
3. `ForwardStepClosed`: the exact operational obligation a finite layer-closure certificate must establish.
4. Semantic `ColorableK` / `VertexCritical6` definitions and subset monotonicity of colorability.
5. Positive witness checkers: `largeRowColorOK_sound` proves semantic large-block intersection colorability from explicit color classes, and `isoRowOK_sound` proves exact permutation-image insertion equality from explicit row witnesses.
6. Proved chromatic-horizon soundness: `colorable_completion_chromatic_horizon` formalizes the “adding r vertices raises chromatic number by at most r” argument and its exact pruning corollary.
7. Proved support/cost horizon reuse: `support_horizon_of_completion` exposes the highclique exact-target support bound in lowclique form.

The explicit-path formulation matters: connectedness is not true of arbitrary subfamilies, so the order-free highclique insertion induction cannot be copied verbatim. A spanning-tree insertion order is required.

## Audit of smart-generation prunes

### 1. Connectedness

Sound, but only as an existential insertion-order argument:

- an exact-critical non-5-colorable intersection graph is connected;
- choose a spanning tree and add its vertices/blocks outward from a root;
- every tree prefix is connected, and adding non-tree blocks cannot disconnect it.

This is not a universal subset invariant. Certificates must therefore close existential insertion paths (`BuildPathFrom`), not arbitrary finset induction.

### 2. Minimum-degree feasibility

Sound as a forward necessary condition. Vertex-critical 6-chromatic graphs have minimum degree at least 5: if `deg(v)≤4`, a criticality-supplied 5-coloring of `G-v` leaves one of five colors unused on the neighborhood of `v`, extending to a 5-coloring of `G`.

At depth `d`, if at most `r` further blocks can be added and a current intersection vertex has `degree + r < 5`, no exact-critical descendant exists. Using an overestimate of `r` is safe.

### 3. Chromatic horizon

Sound. Adding `r` vertices to any graph raises chromatic number by at most `r`. Thus if a prefix is `(5-r)`-colorable and at most `r` blocks remain, every completion is 5-colorable and cannot be an exact-critical non-5-colorable core.

Important certificate simplification: this prune is justified by a **positive coloring witness**. No negative/non-colorability proof is needed.

### 4. Terminal-relevant support/cost horizon

Sharp terminal support equality is not sound at core-generation time because extension blocks can add support. However the following upper-bound horizon is sound in the lowclique terminal branch:

```text
12 ≤ support(W) + 3 * ((23 - cost(W)) / 2)
```

Reason: the remaining size-3/4/5 blocks in the full terminal family have cost at most the residual budget, and triples maximize support gain per unit cost. This is the same arithmetic shape already proved in highclique `TargetViability.completion_support_bound`; it includes extension blocks and therefore does not discard low-support critical cores prematurely.

### 5. Terminal-leaf stopping

Stopping at a non-5-colorable state is sound for exact-critical generation because every proper induced subgraph/subfamily of a vertex-critical core is 5-colorable. Thus a strict prefix that is already non-5-colorable cannot lead to a critical descendant. Over-inclusive terminal leaves are harmless; exact-critical filtering can be a separate size-reduction layer rather than a soundness dependency.

### 6. Exact-isomorphism layer closure

Canonicalization/nauty is not needed for soundness. Only positive isomorphism witnesses are needed:

- a vertex permutation `σ : Fin 13 ≃ Fin 13`;
- transported block masks;
- equality with a stored sorted row.

Negative isomorphism tests are irrelevant: duplicate catalog rows are harmless for completeness. Exact-iso dedup is therefore a compression device, not a logical dependency.

## Key simplification discovered

A complete certificate does **not** need a verified negative graph-coloring checker.

Positive witnesses suffice for the completeness-critical uses:

- parent rows retained as 5-colorable can carry explicit 5-color assignments;
- chromatic-horizon prunes can carry explicit `(5-r)`-color assignments;
- deletion-criticality witnesses are positive colorings of vertex-deleted graphs.

The final raw input's non-5-colorability is an assumption of the branch. If a catalog row happens to be over-inclusive, terminal coloring certificates still apply. Consequently the hardest reflective object is not graph coloring correctness but exhaustive transition closure/no-omission evidence.

## Proposed kernel certificate format `LFC1`

Use chunked layers; every chunk independently kernel-checkable.

### Catalog layer

Reuse the `HZS1`/`USC1` row representation:

- states are sorted lists of 13-bit masks;
- rows are grouped by depth;
- lexical ordering/prefix compression is only storage, not semantics.

### Positive witness layer

For each stored parent row where required:

```text
rowId, K, color[d]
```

Checker obligations:

- every color `< K`;
- if two block masks intersect, their colors differ.

For each isomorphism closure witness:

```text
parentRowId, addedMask, childRowId, permutationWitness
```

Checker obligations:

- applying the permutation to `parent ∪ {addedMask}` and sorting gives exactly `childRowId`'s masks;
- no block permutation certificate is needed because rows are unordered sorted sets.

### Cheap local-prune layer

Shared no-mathlib executable functions, exactly mirroring one implementation:

- block size in `{3,4,5}`;
- masks sorted/distinct;
- linear pair-disjoint insertion;
- cost cap `≤23`;
- replication cap `≤5`;
- no intersection-graph `K6`;
- bounded connectedness;
- degree horizon arithmetic;
- cost/support horizon arithmetic.

### No-omission closure layer

This is the only genuinely large part. For each parent chunk, certificate data must establish that every candidate addition not excluded by a cheap local rule or a positive chromatic witness is represented in the next layer/terminal layer by an explicit isomorphism witness.

A bit-per-candidate uncompressed format would be too large (roughly 2,288 candidate masks per parent). It must be compressed by deterministic candidate intervals/dictionaries and split into many independent chunks. Kernel verification can recompute cheap filters locally, but should not re-run C++ canonicalization or search.

## Soundness difficulty ranking

1. **High:** no-omission transition closure and kernel runtime. Raw generation involves millions of child transitions; monolithic `decide` is infeasible.
2. **Medium:** formal spanning-tree insertion-order extraction for connected finite intersection graphs.
3. **Done in skeleton:** chromatic-increase-by-added-vertices lemma and exact horizon corollary.
4. **Medium:** vertex-critical minimum-degree-5 lemma.
5. **Low:** positive color witness and positive isomorphism witness validation.
6. **Low:** cost/support arithmetic; highclique `TargetViability` already provides the main pattern.

## Recommended implementation sequence

1. Formalize vertex-critical minimum-degree-5 and connected spanning-tree insertion-order extraction as semantic necessity theorems producing `BuildPathFrom`.
2. Define `LFC1` chunk checker and prove that acceptance implies `ForwardStepClosed`, using the now-proved `largeRowColorOK/isoRowOK` witnesses.
3. Generate a small depth-3/4 pilot certificate and measure kernel cost before scaling.
4. Only then decide whether compression is sufficient or whether structural factor-critical/odd-ear mathematics must replace more enumeration.

## Bottom line

The prune logic itself is largely formalizable and not circular. The main real blocker is exhaustive no-omission closure at kernel cost. Positive-only color/iso witnesses eliminate the need to trust or reflect negative coloring and negative isomorphism search, substantially simplifying the certificate.


## 2026-12-11 support13 endpoint alignment update

Newly proved in `E19m/LowcliqueForwardReflection.lean` (rc0, all printed theorems use only
`[propext, Classical.choice, Quot.sound]`):

- `exactH4_largeCost_le23`: exact pair double counting gives `costF(largeBlocks L)=78-L.card`,
  hence cost≤23 from `55≤L.card`. This is the missing endpoint-to-forward arithmetic bridge.
- `replicationCap5_of_noPairwiseSix`: six blocks through one primal point form a pairwise
  intersecting shadow six-clique, so the replication cap is exactly justified in the
  highclique-free lane.
- `extension_at_most_one_triple`: once catalog critical cores have cost≥20, cost≤23 implies
  at most one extension block and it is a triple.
- `intersectionGraph_connected_of_vertexCritical`: the block intersection graph of a
  vertex-critical core is connected, proved through mathlib connected-component colorability;
  this is the first half of the connectedness prune justification.
- `critical_mindegree_five`, `degreePotentialOK_of_critical_completion`,
  `chromaticHorizonOK_of_noncolorable_completion`, `smartViableSemantic_of_critical_completion`,
  and `legal_step_of_completion` remain clean semantic prune justifications.

Remaining implementation-specific gaps for `LowcliqueForwardCompletenessSupport13Endpoint`:

1. connected insertion-order extraction: connectedness is now proved, but the finite noncut-vertex
   recursion must still be formalized to produce a `BuildPathFrom`/connected growth order;
   mathlib already has `Connected.exists_connected_induce_compl_singleton_of_finite_nontrivial`,
   which is the intended recursion step;
2. exact-iso layer no-omission certificate (`LFC1`) and its kernel chunks;
3. catalog theorem `20≤costF` for every critical row;
4. `lowclique355IsoRows` exact constant/interface import and raw-row equality bridge;
5. extension witness coordinate alignment and case split `H=C` versus `H=C∪{triple}`;
6. graph-interface translation between parent-side `finsetBlockIntersectionGraph` and this
   file's `intersectionGraph`/`ColorableK` spelling.

## 2026-12-11 positive-only/nochom certificate audit update

### New semantic theorem

`LowcliqueForwardReflection.lean` now also compiles rc0 with:

- `ForwardCompletionStepClosed`
- `forward_reach_completion_of_stepClosed`

This changes the certificate obligation from closure for every superficially viable child to the mathematically correct completion-relative statement: if `insert B W ⊆ H` for a fixed critical completion `H` satisfying size/cost/depth/vertex-critical/no-pairwise-six, then the child must be represented. This removes the need to certify arbitrary dead-end branches that cannot lie on any critical insertion path.

### Important negative-action semantics flaw

The current experimental action stream is not yet a sound no-omission certificate. In particular `action=3` (`rmaxFailOK`) only checks `remainingCapacity=0`. At capacity there are two cases:

- colorable child: irrelevant to a non-5-colorable completion;
- non-colorable child: can be exactly the terminal completion and must be represented.

The generator orders coloring before capacity, so real emitted `action=3` rows are colorable, but the Lean action itself does not carry or check that fact. Thus `action=3` is not self-contained evidence of non-viability. Similar ordering dependencies must be made explicit or eliminated. This is not a request for negative coloring completeness: positive low-color witnesses are sufficient where they are needed.

### Exact census experiment: remove only chromatic-horizon pruning

Using the exact original generator with only the chromatic-horizon test removed (cost/depth capacity, degree feasibility, connectedness, replication cap and no-K6 retained) gives parent-layer canonical counts:

| depth | original parents | nochrom parents |
|---:|---:|---:|
|1|3|3|
|2|5|5|
|3|20|20|
|4|91|92|
|5|390|407|
|6|1,642|1,893|
|7|7,830|8,893|
|8|37,496|42,139|
|9|72,926|161,449|
|10|46,883|164,207|

Terminal raw rows are unchanged: depth8=2, depth9=2, depth10=194, depth11=239. Runtime was about109s on 8 cores. Positive transition/leaf raw counts sum to **4,830,081**, versus about2.35m positive transitions in the original stream, but the nochrom route eliminates all **5.75m** low-color witness branches. Since positive iso validation measured cheaper than color validation in the depth9 pilot, this is currently the preferred certificate architecture: exact cheap structural/arithmetic prefilters plus positive transitions, with no chromatic negative evidence at internal layers.

### Final-depth filtering measurement

For original depth10 parents scanning all legal depth11 children:

```text
legal             3,501,622
structural ok     3,473,222
mindegree≥5       1,270,647
colorable5        3,470,846
non5                  2,376
colorable5∧deg5   1,268,384
non5∧deg5             2,263
```

Thus the vertex-critical minimum-degree filter alone cuts final-depth potentially relevant colorable rows by about63%. It is necessary but not sufficient as a compression solution.

### Catalog representation measurement

A monolithic balanced `KTree` for depth8 timed out and then hit recursion depth. Splitting the tree into hierarchical small definitions compiles successfully:

- depth8 catalog: 37,496 keys, about1.76MB source, rc0;
- build time/memory: **21.52s / 1.98GB**;
- 1,000 random positive lookups in one kernel theorem: about **2.3ms per lookup** after baseline.

This makes the catalog representable, but millions of random lookups still cost hours single-threaded. A generation-order replay/indexed format remains preferable if it can reduce lookup cost.

### Color-lane audit

The packed color validator's 5-bit size lanes can overflow in isolation, but in this application cost≤23/depth≤11 implies total vertex incidences≤33, so no modular false-positive collision appears possible. Nevertheless I created `LowcliqueForwardFast3.lean` with 6-bit size lanes; it compiles rc0 and the same depth9 pilot costs about1.51s versus1.43s, a small price for removing the overflow side-condition. This module is a prototype, not yet a semantic soundness proof.

### Current recommended architecture

1. Use nochrom exact-iso catalog or a hybrid that only removes the final-depth chromatic cases.
2. Keep cheap structural negative evidence where it is genuinely compact (replication/K6/disconnected/degree arithmetic), because these are positive witnesses of violating `ForwardGeneratorViable` and do not require negative search completeness.
3. Eliminate chromatic-horizon branches by positive transition inclusion where affordable; where not, only positive low-color witnesses are acceptable evidence.
4. Implement no-omission against `ForwardCompletionStepClosed`, not the older unconditional `ForwardStepClosed`.
5. Use hierarchical `KTree` shards as a fallback catalog representation, but design generation-order replay/target-index extraction before committing to full-scale kernel production.

## 2026-12-11 replay/census measurement update

A deterministic no-chrom experiment was run only as a measurement; it is not the proposed certificate format.  Removing the chromatic horizon prune increases total transition obligations from 17,914,440 to 32,896,352 and positive transition edges from 2,348,669 to 4,830,081.  Therefore the final certificate should keep the original chromatic-horizon pruning and carry positive low-color witnesses rather than use the nochrom overapproximation.

Original-stream action totals: capacity 5,575,690; degree 4,159,016; low-color witnesses 5,753,126; replication 21,505; K6 49,586; connectedness 6,848; positive parent/terminal transitions 2,348,669.  Capacity actions are arithmetic-only.  The dominant semantic-validation cost is therefore split between low-color witnesses and positive iso transitions.

The event stream is already generation-order replay shaped: parent row order and candidate order are implicit, while iso events carry target index and permutation.  This supports the highpair-style aligned replay architecture: validate the transition against the referenced already-introduced state instead of performing a separate global catalog lookup for every edge.  Catalog key lookup should be needed only for final interface extraction, not for all 2.35m positive edges.

`E19m/LowcliqueListEvidence.lean` now proves the first semantic evidence bridge end-to-end: the list-level replication witness `repBreachOK` implies an actual replication-cap violation and hence `¬ ForwardGeneratorViable`, assuming row masks are distinct 13-bit masks.  It compiles with only `[propext, Classical.choice, Quot.sound]`.

## 2026-12-11 semantic evidence closure update

`LowcliqueListEvidence.lean` now proves all non-capacity negative evidence bridges at list level, with wf-row wrappers and clean axioms:

* replication: `repBreachOK` ⇒ `¬ ForwardGeneratorViable`
* shadow-K6: `k6BreachOK` ⇒ `¬ ForwardGeneratorViable`
* disconnection split: `connBreachOK` ⇒ `¬ ForwardGeneratorViable` through the NoSplit/insertion-connected equivalence
* low degree: `degBreachOK` ⇒ `¬ ForwardGeneratorViable`
* positive low-color witness: `lowColorBreachOK` ⇒ `¬ ForwardGeneratorViable` at the exact chromatic-horizon bound

`LowcliqueForwardEvidence.lean` combines these with the already proved positive `isoRowOK_sound` theorem.  Its main theorem `childDisposition_of_evidenceOK` turns one validated evidence object exactly into `ChildDisposition` for the completion-relative no-omission interface, again rc0/clean.  Thus the missing checker-completeness problem is now reduced to replay/catalog mechanics, not missing semantic soundness lemmas.

A v2 deterministic event stream was generated in which capacity action3 is eliminated: every capacity-pruned colorable row carries a positive 5-color witness and is encoded as the same low-color evidence lane.  Totals remain 17,914,440 events but are now uniformly classified as 11,328,816 low-color witnesses, 4,159,016 degree witnesses, 2,348,669 positive transitions, and only 77,939 replication/K6/connectivity witnesses.  Raw binary stream size is about 102MB before Lean-specific compression.

Microbenchmarks after subtracting module-loading baseline indicate roughly 0.19ms per list-level color witness and roughly 0.024ms per identity iso witness in one kernel process.  This is sufficient for a parallel chunk plan if the replay/index overhead remains small.

## 2026-12-11 abstract replay skeleton

`LowcliqueForwardReplay.lean` now compiles rc0/clean.  It defines an abstract `RowCatalog` interface (`targetRow` plus semantic lookup soundness) and proves `childEventOK_sound`: a validated packed/list hybrid child event yields exactly the semantic `ChildDisposition`.  This isolates the remaining work to finite data packaging and scan coverage, rather than checker semantics.

A small balanced numeric-index row-tree benchmark (1024 rows) indicates about 0.051ms per kernel lookup after baseline even before optimization.  Positive transitions should therefore be inexpensive: roughly 0.024ms iso validation + 0.05ms index lookup per edge.  List-level color witnesses remain the dominant cost at roughly 0.19ms each.

A v3 stream was generated in which every positive parent/terminal transition is uniform iso evidence with explicit target index and permutation; direct edges use the identity permutation.  This removes the special direct-transition representation gap.

Newly exposed implementation-specific gap: the event evidence is naturally in catalog/representative coordinates, while `ForwardCompletionStepClosed` quantifies over arbitrary `W` with `states i = img e W`.  To close the scan bridge one must either (a) prove `ForwardGeneratorViable` isomorphism-invariance and transport child dispositions along `e`, or (b) reformulate layer closure so the whole insertion path is transported into representative coordinates once.  Cost/cardinality invariance already exists as `costF_img`, but connectedness, degree, chromatic colorability, replication and K6 invariance still need a unified transport theorem.  This is now the main semantic bridge gap; scan-candidate exhaustiveness and row-tree packaging are the main finite engineering gaps.

Transport scaffold added in `LowcliqueForwardReplay.lean`: `img_insert` and `childDisposition_transport_of_viable_invariant` now isolate the exact remaining semantic assumption as a single iff:

`ForwardGeneratorViable (img e (insert B W)) ↔ ForwardGeneratorViable (insert B W)`.

Once this isomorphism-invariance theorem is proved, catalog-coordinate child events transport directly to arbitrary `W` coordinates with no further redesign.

## 2026-12-11 transport closure and scan interface update

`LowcliqueViableIso.lean` now closes the previously isolated semantic transport gap.  It proves rc0/clean, with only `[propext, Classical.choice, Quot.sound]`:

* `forwardGeneratorViable_img_iff` — full permutation invariance of `ForwardGeneratorViable`, including insertion-connectedness, no-pairwise-six, replication cap, colorability/chromatic horizon, degree potential, and cost/cardinality assembly;
* `childDisposition_transport_img` — direct transport of catalog-coordinate child dispositions to arbitrary `W` coordinates.

The constructive colorability direction is proved by pulling a coloring on `img e W` back along `e.symm`; no negative coloring completeness is used.

`LowcliqueForwardScan.lean` now compiles rc0/clean and reduces the entire implementation-specific scan problem to one finite proposition:

```lean
def ForwardScanComplete (cat : RowCatalog)
    (L : Fam → Finset (Fin 13) → Prop) : Prop :=
  ∀ i e W B,
    cat.states i = img e W → L W B → B ∉ W →
    ScanEventCovers cat i e W B
```

The theorem `forwardCompletionStepClosed_of_forwardScanComplete` proves that any catalog/event data supplying this finite scan-coverage property yields the semantic `ForwardCompletionStepClosed`.  Thus coordinate transport is no longer a gap.  Remaining work is finite engineering only:

1. enumerate candidate masks/indices so semantic `Legal` implies the scanned `candList`/legal-index membership (the older `legalBits_of_legal` bridge in `Sat.lean` is directly relevant);
2. package actual catalog rows/target indices and prove lookup soundness;
3. expand the v3 binary stream into kernel-checkable `ChildEvent` chunks whose acceptance implies `ForwardScanComplete`;
4. extract critical-catalog cost≥20 and connect the resulting represented terminal row to the 355-row iso interface and extension-coordinate alignment.

## 2026-12-11 candidate-order repair and finite enumeration closure

A concrete implementation mismatch was found and repaired: the original generator recursion emits the 2288 size-3/4/5 masks in recursive order, while `Sat.lean`/`candList` and semantic scan completeness use numeric mask order.  A first attempted sorted regeneration incorrectly sorted masks without carrying their size labels; this produced false missing transitions and was discarded.  The corrected v5 stream (`/home/ubuntu/lfc5ev_events_d*.bin`) sorts `(mask,size)` pairs together.  It has exactly the same 17,914,440 events and action totals as v3, zero missing/unmatched/bad permutations at every depth, but its per-row candidate order is numeric and therefore aligned with `candList`.

`LowcliqueForwardCompute.lean` now stores `candidates35` in the same numeric order and proves the one-time finite enumeration equality by kernel computation:

```lean
theorem candidates35_eq_filter_range :
  candidates35 = (List.range 8192).filter (fun m =>
    decide (3 ≤ popc m) && decide (popc m ≤ 5)) := by
  decide +kernel
```

The theorem compiles rc0 and depends only on `propext` (no `Classical.choice` even).  This closes the finite candidate-exhaustiveness-format gap: semantic legal candidates already land in `candList` via `encode_map_mem_candList_of_legal`, and the external v5 stream is now generated in that same numeric candidate order.  The remaining engineering gap is event/catalog decoding and proving that acceptance of the embedded stream chunks yields `ForwardScanComplete`.

## 2026-12-11 critical-cost catalog fact closure

The exact `Lowclique355IsomorphismCertificates.lean` artifact was copied into the project and independently compiles rc0 with the expected axiom profile.  A new module `Lowclique355CriticalCost.lean` defines `criticalIsoRows = lowclique355IsoRows.take 241` (the normalized export is exactly 241 critical rows followed by 114 one-triple extensions) and kernel-checks:

* `criticalCostOK_true`: every critical canonical row has `20 ≤ costL`;
* `criticalWfOK_true`: every critical canonical row is a wf 13-bit row;
* semantic corollary `costF_stateOfMasks_ge20_of_mem_criticalIsoRows`: `20 ≤ costF (stateOfMasks can)` for each critical catalog row.

Thus the catalog-cost hypothesis required by `extension_at_most_one_triple` is now an actual kernel theorem, not an external measurement.  The exact critical ordering/data dependency is explicit: first 241 rows critical, final 114 rows one-triple extensions.

## 2026-12-11 fast-table repair and depth1 pilot acceptance

The depth1 pilot initially failed even after sorting `candidates35`.  The cause was a second stale ordering layer in `LowcliqueForwardFast2.lean`: `candM35`, `pairT35`, and the size masks still encoded the old recursive candidate order.  These tables have now all been regenerated in numeric mask order:

* `candM35`: 13-bit candidate table;
* `pairT35`: unordered-vertex-pair conflict columns indexed in the same numeric candidate order;
* `sizeMask3/4/5`: cost filters in the same order;
* `candT35`: inverse mask→index table, also regenerated consistently.

After this repair, the regenerated v5 depth1 bitstream pilot `LFC1FastPilotV5.lean` kernel-checks all 2,288 depth1 events end-to-end:

```lean
theorem root_depth1_streamOK :
  (checkRowsP memD1 (fun _ => false) 0 rootRows streamD1).1 = true := by
  decide +kernel
```

It compiles rc0 with printed axioms `[propext, Quot.sound]`.  This is a computational replay milestone only: it validates the exact bitstream/action decoding and positive iso transition checks, but does not yet by itself produce the semantic `ForwardScanComplete` theorem.

### Depth1/depth2 replay milestones

`LFC1FastPilotV5.lean` now kernel-accepts the entire corrected v5 depth1 stream: 2,288 positive transition events in 76.56s using 7.52GB peak memory, rc0, printed axioms `[propext, Quot.sound]`.

`LFC2PilotV5.lean` kernel-accepts the entire corrected v5 depth2 stream: 3,979 events (2,529 positive transitions, 1,100 connectivity witnesses, 350 degree witnesses), rc0, printed axioms `[propext, Quot.sound]`.  This validates event decoding, candidate scan order, packed-row endianness, positive iso target keys, and the compact connectivity/degree checker behavior at computational level.

A pure scan-no-omission theorem is now in `LowcliqueForwardFast2.lean`:

```lean
theorem consumeLegalP_sound_scan ... :
  (consumeLegalP ... sis s).1 = true →
  ∀ si ∈ sis, ∃ a payload, actionOKP ... a payload = true
```

Thus an accepted bitstream really does contain one accepted action for every enumerated legal candidate index.  The remaining semantic gap is action-level soundness/catalog correspondence, not scan omission.

### Depth3 replay milestone

`LFC3PilotV5.lean` kernel-accepts the entire corrected v5 depth3 stream: 4,330 events (2,684 positive transitions, 371 connectivity witnesses, 1,115 degree witnesses, 160 low-color witnesses), rc0, printed axioms `[propext, Quot.sound]`.  Direct compile time/memory: 268.01s, 16.32GB.  This computationally exercises color-witness decoding in addition to transition/connectivity/degree actions.  The memory curve confirms that deeper layers require row/action chunking or optimized packed color validation; monolithic per-depth kernel replay is not scalable to depth10/11.

### Semantic decoder architecture

A new `LowcliqueForwardSemanticScan.lean` module has been added.  It does **not** rely on negative correctness of the compact implementation checkers.  Instead, each compact witness is decoded into explicit semantic evidence (`rep`, `k6`, `conn`, `degree`, `lowColor`, or positive `iso`) and independently validated by the proved list-level validators.  Positive iso payloads now carry the catalog target index in low bits plus the 65-bit permutation above it.  This is the intended kernel-certificate architecture: compression affects only decoding efficiency, never semantic trust.

## 2026-12-11 semantic scan bridge closed

`LowcliqueForwardSemanticScan.lean` now contains a compiled end-to-end positive-only scan soundness chain:

1. `scanActionSemOK` decodes compact witness payloads into explicit semantic evidence and validates them with the proved list-level validators. Positive iso actions additionally bound-check the catalog target index.
2. `scanActionSemOK_sound_negative` proves every accepted negative action implies `¬ ForwardGeneratorViable` for the semantic inserted child, including the sorted-row/permutation bridge.
3. `scanActionSemOK_sound_iso_parent/terminal` prove every accepted positive action produces an actual target row plus a vertex equivalence relating it to the inserted child.
4. `consumeCertScanMasks_sound_scan` proves scan acceptance gives one accepted action for every candidate in the explicitly scanned list.
5. Crucially, scanning now iterates `candList parent` directly, the proved finite legal-candidate list, rather than a compressed legality bitset. Thus no unproved bitset-completeness lemma remains in the semantic architecture.
6. `childDisposition_of_checkRowCertMasks` combines semantic legality (`encode_map_mem_candList_of_legal`), stream acceptance, action soundness, and permutation transport into:

```lean
ChildDisposition ι states (insert B W)
```

for an arbitrary semantic parent `W` represented in coordinates by `stateOfMasks (unpackP rowP depth) = img e W`.

This closes the generic scan/reflection bridge. What remains is finite data/catalog engineering: embed the layer streams and target-row tables, kernel-accept them in manageable chunks, extract per-row acceptance, and connect the resulting represented critical/terminal rows to the 355-row interface.
