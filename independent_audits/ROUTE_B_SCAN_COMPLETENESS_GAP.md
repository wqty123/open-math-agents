# Route-B scan-completeness gap audit

Status: architecture audit, corrected after the need-guarded/completable coverage
interfaces were compiled. This supplements `FUSED_LEAF_CLOSURE_SIZE_AUDIT.md`.

## Corrected conclusion

Backward no-omission is **not** a mathematical blank. The following interfaces now
isolate the required induction and witness-stream logic:

- `NeededScanCoverage` and `MinNeededScanCoverage`: shard-local deletion/orbit
  induction guarded by a hereditary `Needed` predicate, including minimum-selected
  deletion variants;
- `CompletableScanCoverage`: dense/completable specialization, including the cost-22/23
  terminal pruning theorem;
- `ScanWitnessStreamCoverage`: count-aligned finite witness completeness;
- `SizeInterSatInterface.scanInsertionCoverage_of_satOKScanStream2_unionEndpoint`:
  executable-stream scan coverage over the union internal/terminal catalog.

Consequently, the remaining blocker is precise finite instantiation and binding of
`satOKScanStream2` (or a need-guarded selected-edge variant), not absence of the backward
induction theorem.

## Positive consequence for hybrid v3

The earlier claim that hybrid v3 is insufficient merely because it keeps only selected
incoming edges was too strong. Under need-guarded backward induction, a shard does not
have to certify every forward sibling. If `Needed` is the orbit/ancestor closure of the
shard's terminal rows, then in principle one kernel-validated incoming generation edge
per needed node can suffice: the induction only needs some orbit certificate for the
specific child reached on each backward path.

Thus cap4096 hybrid evidence is a plausible production substrate. This is materially
more favorable than the first version of this audit.

## Remaining hard obligations

1. **Need-guarded finite instantiation.** Current `checkNodeScanStream2` is still a
   per-node all-quickScan-candidate stream checker. It is not yet the same shape as the
   abstract `Needed`/minimum-selected induction. Either bridge the stream checker to the
   need-guarded theorem or emit a selected-edge certificate keyed by backward chains.
2. **Membership oracle coupling.** `scanInsertionCoverage_of_satOKScanStream2_union*`
   uses one `mem` both for parent-node lookup (`hmem`) and internal-child certification.
   Instantiating `mem = validBlocksBits` is not enough as written, because `hmem` would
   require every valid row to have a serialized node. A production interface likely
   needs separate parent-node membership, intermediate-row validity, and scan-reachable
   membership oracles.
3. **Row reconstruction.** Memoized topological reconstruction must be integrated with
   type1/type2 permutation application and kernel-checked exact rows.
4. **Permutation/reference validation.** Every type1/type2 incoming edge must connect
   the derived child to the canonical/orbit representative actually used downstream.
5. **Minimum-parent witness correctness.** Maximal-SI candidate masks, candidate-group
   completeness/contiguity, minimum-key comparisons, and permutation invariance of the
   selected key must all be kernel-reflected. Xorshift16 removes the arithmetic barrier
   but not these metadata obligations.
6. **Terminal/catalog alignment and coloring.** Generated terminal rows assigned to the
   shard must align with the catalog rows whose valid/dense/coloring conjuncts are
   proved in the same logical artifact.
7. **Evidence-format binding.** Exact stream/version/layout and input hashes must be
   represented by generator-emitted constants or another replayable binding; `/tmp`
   artifacts cannot be implicit final assumptions.

## Why size is still not the whole question

Hybrid v3 cap4096 size projections may fit 512KiB, but that only shows the positive
evidence can be embedded. It does not yet prove the evidence has the exact logical shape
required by need-guarded no-omission. Conversely, the need-guarded theorem means the
full 2,455,025-edge global sibling stream is not necessarily required inside every leaf.

## Practical recommendation

Do not mass-produce fused leaves yet, but prioritize a narrow canary over further size
modeling: one small cap4096 shard should prove, end-to-end for a few rows, that

```text
needed ancestor closure membership
+ selected incoming edge validation
+ exact row reconstruction/permutation
+ minimum-parent candidate metadata
⇒ CertOrbit Certified child
```

using only standard axioms. If that instance closes, route B becomes a real production
candidate; if it exposes membership/order gaps, those gaps—not key arithmetic—are the
correct next target.
