# Scan-oracle reduction DAG addendum — 2026-12-13

Status: production architecture recommendation from the scanmem/bitplane line.  This supersedes the older assumption that cap12288 coloring leaves can inline the full scanstream.

## 1. Hard evidence constraints

The v4 scanstream is now the correct production evidence shape:

| quantity | exact value |
|---|---:|
| key-complete cap16384 scan shards | 151 |
| nonzero-internal scan nodes | 79,098 |
| parent line-mask entries | 692,827 |
| internal witnesses | 2,455,025 |
| deferred terminal cost22/23 edges | 10,209,743 |
| max scan nodes/shard | 2,515 |
| max raw binary bytes/shard | 103,779 |
| max direct Lean literal payload estimate | 222,738 chars |

Leaf-wise replication measurements rule out putting this evidence inside the existing coloring leaves: the two support trees duplicate internal witnesses as `2 × 2,455,025 = 4,910,050`, and the worst cap12288 coloring leaf would need 1,285,807 internal witnesses.  That cannot fit a 512KiB OMA proof file.

Therefore the scanstream must be an independent scan-oracle reduction layer, not leaf-local evidence duplicated under coloring shards.

## 2. Scan checker semantics

Use the valid-child checker form:

```text
attemptOKDerivedValid:
  witness permutation id is in bounds
  derive child rows through balanced permAt lookup
  validBlocksBits derivedChildRows = true
```

Do not serialize a separate membership oracle for the 1,147,085 distinct internal child states.  In this recursive scan construction, `mem` does not need to be finite scan-node membership: the child is reached because it is derived from an already validated positive parent edge.  A stronger finite-catalog `mem` can be added later only if the final induction theorem explicitly requires it.

Terminal cost22/23 edges consume no permutation witness and are not recursive scan nodes.  Their generation must be carried by terminal-row/type0 generation certificates in the dense catalog layer.  Catalog membership alone is circular terminal evidence unless each catalog row carries an independent generation witness.

Balanced `permAt` is mandatory.  The valid-child microprototype showed:

| lookup path | batch | result |
|---|---:|---|
| naive linear list, low-id | 500 root witnesses | 17.11s / RSS8.64GB |
| naive linear list, high-id | 500 root witnesses | >52s / >17GB, unfinished |
| balanced tree, high-id | 500 root witnesses | **10.27s / RSS7.55GB** |

The binary witness stream and dictionary format can remain unchanged; the Lean generator must emit a balanced lookup tree rather than `List.getD`.

## 3. Mixed-size bitplane reflection is now available

`lean_tree/BitplaneDerivedMixedTake.lean` compiles modularly with only standard axioms.  It proves both directions:

```text
LaneInput.scanInsertionOK_of_derivedMixedTake_lane
LaneInput.mixedTakePlane_true_of_scanInsertionOK
```

Axioms for both are exactly:

```text
[propext, Classical.choice, Quot.sound]
```

This closes the uniform-triple-only gap.  In particular, it handles rows smaller than the candidate where no same-size row exists and `TiedPass` is vacuous.  Pair legality, nonmembership, size dominance, tied-pass soundness, and no-omission are bitplane-reflected.  The remaining explicit arithmetic inputs are candidate size range, the cost cap, and pair-list completeness/soundness.

Measured semantic closure cost:

| artifact | bytes | compile | RSS | status |
|---|---:|---:|---:|---|
| full mixed inline closure | 298,827 | 27.17s | 7.85GB | rc0 |
| comment/print-stripped mixed closure | 281,692 | 20.31s | 7.90GB | rc0 |
| stripped + declaration-DCE mixed closure | **99,822** | **13.69s** | **6.96GB** | rc0, standard axioms |

The scalar SIUnion stream semantic closure remains smaller (33,331 bytes, 5.36s, RSS6.72GB) and overlaps part of the bitplane dependency cone.  Do not simply sum them as independent final size; the simple worst-case sum is still only:

```text
222,738 scan payload + 99,822 mixed bitplane semantics + 33,331 scalar stream semantics
= 355,891 bytes
```

This leaves about 156KiB under the 512KiB raw-file cap before decoder/glue and before accounting for overlap.  Balanced lookup tree generation overhead must be measured, but the format no longer appears impossible.

## 4. Lane organization

Do not split scan nodes into fixed 256-lane leaves and do not pad every shard to 4096 lanes.

Recommended scan-shard lane width:

```text
W = exact nonzero-internal scan-node count in that v4 shard
```

Evidence:

- max v4 shard node count is 2,515, already below 4096;
- shard0 has only 20 nodes but 16,067 internal witnesses, so fixed4096 padding would waste most bignum lanes;
- Lean `Nat` bitplane cost scales with significant bit width/limbs, not with the nominal power-of-two bound;
- lanes are scan nodes, while cap16384 is a witness-count cap, so node-count imbalance is expected and not a reason to split;
- splitting to 256 multiplies the fixed semantic/elaboration cost without reducing total lane-candidate bitwork.

Use one bitplane batch per scan shard.  Candidate iteration remains outer-loop over the fixed 2,288 candidate list.  Bitplanes filter all node×candidate pairs; scalar/balanced-permutation derivation is reserved for accepted internal edges.  A candidate×node packed-lane redesign is possible in principle but is not needed for the first production format and would require lane-varying candidate planes.

On this 31GB VM, the 6.96GB DCE semantic closure means practical compile parallelism is about 3 scan proof files before accounting for payload/kernel spikes; 4 parallel jobs are likely memory-fragile.

## 5. Recommended reduction DAG

### Layer S: scanstream shard proofs — 151 leaves

Each v4 cap16384 shard proves an interval-qualified semantic scan-catalog proposition.  The proof internally contains:

1. packed row/witness/permutation constants and format-version/hash binding;
2. exact-width row bitplanes;
3. mixed-size bitplane scan reflection;
4. candidate-order/witness-order validation;
5. balanced `permAt` child derivation;
6. `validBlocksBits` validation of every internal derived child;
7. terminal-edge skipping with cost22/23 boundary validation where applicable.

The exported proposition should be semantic, not a boolean over proof-local checker definitions.  It must roughly say that the existential scan-node catalog for the key interval is valid and closed exactly for internal scan-insertion edges.  Checker implementation details stay proof-local.

### Layer SM: scan merge tree

Merge scan shards by contiguous parent-key intervals in binary or arity-4 nodes.  Merge logic is catalog union plus key-range case split.  The root proposition is `ScanInternalComplete` over the full keyspace.

Zero-internal nodes remain omitted.  Terminal edges are not recreated in this layer.

### Layer C: dense catalog/coloring leaves — existing 585 cap12288 production leaves, reshaped

Each dense leaf should prove only same-catalog facts:

- every catalog row is valid and dense for its support class;
- every catalog row has the required proper coloring;
- every catalog row carries a terminal/type0 generation certificate linking it to scan enumeration;
- key/bucket membership needed for routing.

It should not independently assert global scan coverage.  Coloring merges combine these catalog facts by union.

The current `tree-reduction` leaf endpoint template, which puts unconditional coverage in every leaf, is not aligned with the v4 evidence.  It either forces impossible scanstream duplication or circular use of the catalog as terminal evidence.

### Layer A: coverage adapter

A single upper adapter combines:

```text
ScanInternalComplete + DenseCatalogFacts + terminal row generation certificates
```

and proves dense catalog coverage by backward maximal-deletion induction:

1. for a valid dense target `G`, choose a maximal-size/max-intersection deletion;
2. the reverse insertion satisfies `ScanInsertionOK` by the frozen mixed-size reflection;
3. internal cost≤21 steps are covered by the root scanstream catalog;
4. terminal cost22/23 dense states are covered by their row-local generation certificates;
5. key routing selects the correct dense catalog shard;
6. conclude orbit representation in the union coloring catalog.

This adapter is where `ScanInsertionOK ↔ MaximalSI`/maximum-witness mathematics belongs.  It should be proved once, not duplicated in 585 leaves.

### Layer R: upstream H1/H2 adapter

The existing root adapter can then use dense coverage plus proper-coloring facts to prove the upstream support12/support13 endpoints.  Support12/support13 remain separate final trees but can share the same scan-oracle root logically; if OMA tree structure cannot share a sibling computationally, the exported semantic proposition can still be reused as a hypothesis while the proof artifact exists once in the scan branch.

## 6. Lint/statement blocker that must be decided now

OMA reduction files cannot define arbitrary scan helper constants, and proof-local definitions are invisible to parent reductions.  Therefore scan shard hypotheses cannot mention `checkNodeScanStream2`, bitplane functions, packed streams, or proof-local catalog decoders.

There are only two viable options:

1. put the general mathematical scan vocabulary (`ValidBigline`, scan insertion/maximality, key expression, internal-edge catalog shape) in the original target statement module or another legally importable statement-level module; or
2. compress the whole semantic scan-shard proposition into each reduction `H` body using local `let`s below the 2000-character cap.

Do not export bare checker booleans.  They are not meaningful parent-level propositions and would make the reduction logically unsupported.

## 7. Immediate production consequences

1. Freeze v4 cap16384 as the scanstream evidence width.
2. Freeze exact-width scan-node bitplane batches; no 4096 padding and no 256 splitting.
3. Generate balanced `permAt` lookup trees in Lean, while retaining the binary v4 dictionary format.
4. Treat mixed bitplane reflection as the production scan filter; use scalar SI reflection only as a semantic bridge/fallback.
5. Redesign the reduction tree so scan coverage and coloring catalog facts meet at an upper adapter; do not generate more unconditional-coverage leaf endpoints from the current template.
6. Add independent terminal generation certificates to dense catalog rows before relying on deferred terminal edges.
