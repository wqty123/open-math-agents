# Scan/catalog/mem-oracle canary architecture audit

Date: 2026-12-12
Status: independent audit/design note, not a production proof leaf.

## Independently verified base facts

1. The scalar rows stream micro leaf `ScanStreamV2RowsMicro3158` compiles in about
   8.57s/4.49GB for one node. Recursive scalar stream validation cannot scale.
2. `ScanStreamAlignedBridge` compiles with only the allowed axioms. It proves:
   - candidate-aligned independent witness validation implies exact recursive
     SPEC-v2 `checkNodeScanStream2` after compressing internal witness slots;
   - the scan predicate can be parameterized instead of tied to scalar
     `quickScanMask`;
   - the catalog oracle can be order-insensitive, so `sortNatList` need not be
     executed in the kernel compute path.
3. `BitplaneLaneVaryingReference` compiles through its full dependency chain with
   clean axioms. The semantic chain insertion -> unordered family equality ->
   permutation mux -> representative -> `CertOrbit` already exists.
4. `BitplaneScanVarStrict` and `BitplaneScanVarTied` already compile. They provide
   lane-wise semantic soundness/completeness for strict-larger and tied scan cases,
   including internally derived tied maxima/argmax coverage in the tied case.

## Recommended production interface

Use the parameterized rows interface from `ScanStreamAlignedBridge`:

```lean
satOKScanStreamRowsAlignedWith
satOKScanStreamRowsWith_of_aligned
sat_step_scanStreamRowsWith
```

The plane-native scan predicate does not need to be bit-for-bit identical to the
scalar `quickScanMask`. It must be complete for `SIScanInsertionOK`; soundness is
also needed in practice so that no impossible internal witnesses are demanded.
The aligned/compressed witness logic follows whichever predicate is selected.

## Lane/data layout implications

### 1. Candidate lanes

There are 2288 root candidate masks of sizes 3/4/5. A natural shard packs candidates
into lanes, chunking 512-1024 lanes per independent kernel lemma. Candidates are
fixed catalog data and can be pretransposed.

### 2. Parent-node batching constraint

`scanVarPass` takes lane-varying parent row planes but scalar shared `sizes` and
`mx`. Therefore a scan batch cannot freely mix arbitrary parent size profiles.
Practical options:

- group nodes by exact parent size profile and maximum size;
- or generalize `sizes/mx` to lane-varying plane inputs.

Grouping is simpler but may increase shard count. A production shard should state
which one it uses. Parent-bucket packing must be intersected with size-profile
grouping unless the scan kernel is generalized.

### 3. Internal/terminal split

The internal branch is still cost-exact:

```text
costL parent + candidateCost <= 21
```

For a fixed parent node this is a scalar condition per candidate size. Across a
lane batch it must either be plane-computed from lane-varying parent cost or kept
uniform inside a narrower batch. This condition is part of witness compression and
cannot be approximated.

### 4. Terminal branch

The terminal branch validates:

```text
validBlocksBits (candidate :: parent) && 22 <= costL (candidate :: parent)
```

This is independent per candidate slot after alignment and can be plane/chunk
validated. It should reuse the scan legality/cardinality/cost planes rather than
typed Finset construction.

### 5. Child permutation rows

`attemptOKDerived` canonically sorts rows, but production need not sort them:
`memRowsCatalog_sortNatList_iff` and
`attemptOKDerived_of_unsorted_memRowsCatalog` show that an order-insensitive
catalog oracle makes unsorted permutation-image validation sufficient.

The required hot operation is therefore:

```text
apply permutation to parent rows + candidate row
validate unordered row-family equality against a catalog representative
```

No sorting network is needed.

### 6. Permutation orientation warning

`muxRowPlanes` in `BitplaneLaneVaryingReference` reflects as `map e.symm`, while
`applyMaskPos/posEquiv` is the forward permutation. Thus scan witness digit planes
must encode the inverse convention relative to stream permutation words. This is
not a correctness bug, but generators must not mix the two orientations.

### 7. Catalog representative lookup

`BitplaneFamilySetEquality.familySetEqPlane` already validates unordered row-family
equality plane-wise. Catalog lookup should be cluster-based:

- cluster target representatives by parent bucket / row count / size profile;
- use bitplane mux trees for lane-varying representative planes;
- validate `familySetEqPlane` against the muxed representative;
- use positional indices only as untrusted hints outside the kernel.

The previously measured mux-vs-positional benchmark strongly favors bitplane mux.

## Remaining hard gaps before a real canary

1. Freeze the exact H-statement/checker template with kernel/mother.
2. Choose lane dimension: candidates, nodes, or witness slots. A hybrid is likely:
   candidate lanes inside one node/group, plus outer node chunks.
3. Build one exact size-profile group with real SS01 rows and witnesses.
4. Plane-validate cost splitting, scanVarPass inputs, `hfull` tied coverage, and
   valid parent row cardinality alignment simultaneously.
5. Validate permutation application and unordered catalog hit plane-wise.
6. Demonstrate advisor performance gates on 32-row and 512-lane samples.
7. Only then scale to parent-bucket-aligned shards.

## Assessment

The scan/catalog side is much closer semantically than earlier estimates suggested.
The large remaining risk is not missing semantic glue; it is exact lane layout,
batching invariants, and production compute integration. The aligned bridge and
unsorted oracle remove two major unnecessary kernel computations: recursive stream
consumption and canonical sorting.
