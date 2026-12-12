# Scan Positive-Closure Audit (critical)

Date: 2026-12-13
Input: canonical `sicm0001_edges_v1.bin`, hybrid minimum-parent/type0 evidence v3.

## Question

Does a leaf catalog containing terminal rows plus their minimum-parent first edge and subsequent type0 definitional ancestors support the stronger local positive scan-closure theorem required by restored endpoint v1.1?

Scan edges are assigned by the parent's intrinsic `key3` interval, per current production instruction.

## Exact keyed audit, cap12288

All 12,664,768 canonical scan edges were checked.

```text
parent key outside all intervals: 0
edges with parent present in corresponding shard catalog: 12,362,010
of those, child missing from same shard catalog: 4,841,587
distinct missing children: 2,580,150
worst shard: 92, missing child edges 124,886
```

Therefore the ancestor-only catalog is not positive-scan closed and cannot prove the asserted strong scan-closure conjunct.

## Minimum forward closure needed by key-conditioned scan conjunct

Expansion rule: for every catalog node whose own key lies in the shard interval, add all positive scan children. Out-of-range children are witness-only and do not recursively expand. This is the minimum closure implied by the endpoint scan quantifier.

```text
cap12288: nodes mean 24272.4, p50 20697, p90 41070, p99 51359, max 117328, sum 14199372
cap4096:  nodes mean 8224.56, p50 6910, p90 13810, p99 17755, max 45449, sum 14508131
```

Replication is only about 2x globally, but hot key intervals are highly skewed. Adaptive key cutpoints weighted by forward-closure cost might approach a 16k-node/file width (theoretical occurrence lower bound roughly 900 files at exact balance), or the architecture needs an independent global scan mem-oracle layer.

## Artifacts

- `audit_positive_closure_keyed.cpp`
- `audit_forward_closure_keyed.cpp`
- `HYBRID_SCAN_EVIDENCE_FORMAT_V3.md`

Both audit programs reconstruct scan state rows only from the type0 forest and first validate:

```text
target rows 7157240 rowmaskbad 0
assignmentbad 0
terminalMinParentKeyBad 0
```
