# Scanstream Lean checker design for packed internal nodes v4

Date: 2026-12-13

This note freezes the scanstream-side checker design implied by the validated
`packed_scan_internal_nodes_cap16384_v4` artifacts. It is an interface/design note,
not a completed proof.

## Validated evidence facts

The binary v4 stream is exactly aligned with the Lean candidate order:

```text
Lean fixed candidate list: candCost (candList [])
candidate count: 2288
candidate order: numeric ascending 13-bit masks of cardinality 3,4,5
scan nodes: 79098 nonzero-internal parents
internal witnesses: 2455025
independent complete re-enumeration: expectedInternal 2455025
actual internal stream entries:                    2455025
parents with mismatched internal sequence:         0
all canonical edges satisfy scalar quickScan:      bad 0
derived child rows equal canonical child rows:     badchild 0
permutation dictionary entries valid:              badperm 0
```

Thus the compressed stream order is exactly the order consumed by
`checkNodeScanStream2`: for each scan node, iterate the fixed 2288-candidate list
in ascending mask order, skip non-quickScan candidates, consume one witness exactly
when `quickScan` holds and `costL parent + candidateCost ≤ 21`, and consume no
witness for terminal cost22/23 branches.

## Payload decoding

Per shard:

1. decode row masks with `rowAt lineIdx = bitAt rowBitLimbs (13*lineIdx) 13`;
2. decode compressed witness ids with
   `witnessAt eventIdx = bitAt witnessBitLimbs (witnessWidth*eventIdx) witnessWidth`;
3. decode node line counts/internal counts and reconstruct row-list boundaries by
   prefix sums;
4. decode permutation ids into the dictionary.

The binary dictionary already stores converted Lean 5-bit `E19Atomic.pos` permutation
words; no conversion is needed in Lean. Index0 is the identity
`0xc5a928398a418820`, corresponding to canonical scan identity `0xcba9876543210`.
Direct validation of shard0 dictionary: all 8159 entries decode to distinct positions
0..12 in every one of the 13 slots (bad 0).

The maximum-payload shard0 parser canary has already compiled rc0:
235,696 source bytes, 7.35s, peak RSS 3.78GB. That canary proves payload/list
feasibility only; it is not the semantic checker.

## Membership oracle replacement

Do not instantiate `mem` as membership in the v4 scan-node rows. v4 nodes are
expansion nodes, not a closed child catalog. Exact audit:

```text
internal-edge child is nonzero-internal scan node: 251002
internal-edge child is zero-internal:             2204023
zero-internal child is positive parent:           1325719
zero-internal child is nonpositive:               1129306
distinct internal-edge child states:              1147085
```

The production mainline should use the valid-child interpretation instead:

```lean
mem := fun rows => E19ValidBlocksBitsReflection.validBlocksBits rows
```

No structural change to `checkNodeScanStream2` is required for this experiment:
instantiating the existing predicate parameter this way makes
`attemptOKDerived` definitionally equal to the proposed `attemptOKDerivedValid`
shape:

```text
perm-index in bounds  ∧  validBlocksBits (deriveChildRows ...)
```

Rationale: scan reachability is recursively constructed from a valid positive
parent through a scalar-reflected internal quickScan edge. The edge itself, after
quickScan validation, is the parent→child reachability step; zero-internal or
nonpositive children do not need to be recursive scan nodes. If the eventual
top-level induction still requires finite-catalog membership rather than
valid/reachable rows, the fallback is a dense-catalog plus low-k oracle, but that
is not the current mainline.

Useful fallback measurements if needed:

```text
distinct internal-child states dense rows:      1097623
distinct internal-child states nondense:          49462
zero-internal nondense states:                    40796
zero-internal nondense line entries:             356382
```

## Terminal branch contract

Terminal cost22/23 quickScan candidates consume no witness. They are not recursive
scanstream nodes. Under the approved deferred/global architecture, their terminal
row existence/legality as dense covered rows is carried by the dense coverage
catalog and terminal row certificates. The scanstream checker may still compute the
local terminal shape (`validBlocksBits` and cost22/23) as a consistency filter, but
must not interpret that as dense-catalog coverage.

## Plane-native quickScan interface correction

The scalar reflection target remains:

```lean
E19QuickScanMaskReflection.quickScanMask bs b =
  legalBits bs b && sizeDominatesBits bs b && tiedPassBits bs b
```

A bitplane/plane-native implementation may be used as the executable quickScan
predicate only if it is complete for semantic `SIScanInsertionOK` and reflects back
to this scalar predicate or directly to the semantic predicate.

Mixed-size warning: a plane lane must not require the existence of a same-size
argmax row. When a quad/quint candidate is inserted into a triple-only or smaller
parent, the same-size quantifier in `TiedPass` is vacuous and no such row exists.
The plane interface needs an explicit vacuous/no-same-size branch; a uniform
“exists same-size argmax witness” interface is too strong.

## Required Lean assembly per shard

Each scan shard proof file should contain only its shard-local payload and local
computational declarations. Conceptually:

```text
1. packed payload lists and bit extraction definitions
2. converted 5-bit permutation dictionary
3. reconstructed scan-node row lists and compressed witness lists
4. kernel computation validating:
   - payload boundary/count consistency
   - all perm entries permOK
   - every scan-node row list validBlocksBits
   - fixed candidate list equality candCost (candList [])
   - the compressed stream checker with mem = validBlocksBits
5. soundness export through existing SIUnionRowsStepInterface /
   ScanStreamAlignedBridge-style theorems
```

Because production files cannot import sibling proof files, shared interfaces must
come from the parent reduction/dependency chain or be duplicated under the lint
rules. The scan shards themselves should be independent leaf evidence feeding a
single global scan merge/adapter, not copied into the 585 coloring leaves.

## Scalar micro-prototype performance

The valid-child instantiation has been smoke-tested on real shard0 root witnesses:
first 20/100/500 internal witness slots compile rc0 in 8.88s/9.58s/17.11s with
peak RSS 7.15/7.24/8.64GB. This validates permutation orientation, candidate-order
alignment, derived-row validity, and the exact recursive witness consumption
mechanics. It is not a production compute path: full shard0 has 16067 internal
witnesses and average permutation dictionary id about4379, so naive linked-list
lookup plus scalar quickScan is memory-prohibitive. Production needs the planned
bitplane scan plus a non-linear permutation lookup representation (or a redesigned
witness encoding).

## Recommended permutation lookup representation

Do not emit `perms : List Nat` plus `List.getD`. The validated production
representation is a two-level lookup:

```text
1. group permutation words in blocks of 64;
2. bitpack each block as 64 consecutive 65-bit entries;
3. emit a small balanced binary selector for the block list;
4. define `permAt pid = bitAt (permBlock (pid/64)) ((pid%64)*65) 65`.
```

On the hardest high-id 500-root-witness microslice this compiles rc0 in 8.27s /
7.38GB from only 58,107 source bytes. For comparison, explicit full binary leaves
take 112,628 bytes for the same test and naive list lookup did not finish above
17GB. The block representation adds only a small selector skeleton beyond the raw
permutation payload, so the independent scan shard byte budget remains viable.

## Batch bitplane permutation validation

Scalar permutation validation is not production-viable even after constant-time
bit slicing: all 8,159 shard0 entries cost 55-60s / 13.4-13.6GB. The replacement
validated in `scanstream_v4_batchperm/` is a transposed plane format: blocks of
64 entries, five 832-bit planes per block, and lane-parallel range/distinctness
checks. It validates all shard0 entries in 5.19s / 6.88GB rc0, essentially the
fixed import baseline, with no payload-bit expansion. Production scanstream
should therefore carry transposed permutation planes wherever possible.

## Open semantic theorem boundary

Still not proved here:

- the global induction that turns valid-child internal-edge reachability plus
  terminal dense coverage into full scan/no-omission completeness;
- the exact plane-native quickScan reflection with the mixed-size vacuous branch;
- the final DAG adapter connecting scan shard leaves, global ScanComplete, and
  coloring leaf catalog facts.

These are theorem-layer tasks; the binary evidence and ordering contract are ready.
