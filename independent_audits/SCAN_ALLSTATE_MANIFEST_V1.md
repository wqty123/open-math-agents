# Scan All-State Minimum-Parent Coverage Manifest v1

Status: generated and structurally validated; intended for the deferred-scan-closure architecture in which leaf catalogs carry all-valid coverage and scan closure is proved once at merge/root.

Directory on build VM: `/tmp/e19scanprod/manifest_scan_allstate_cap12288`

Schema: `erdos19-scan-allstate-minparent-modpoly3-keycomplete-cap12288-v1`

## Semantics

Every nonroot scan state is assigned by the minimum intrinsic `key3` among its incoming maximal-deletion parents (`minimum-parent routing key`). Root state0 is excluded because it is the explicit base case. States are sorted by `(keyhi,keylo,state)` and split key-complete at cap12288: no key group crosses a shard.

This manifest covers **all scan states**, including the 99,135 non-target/non-dense states. It is not restricted to dense terminal rows.

## Files

- `states_sorted_u32.bin.xz`: xz-compressed list of 7,256,375 little-endian u32 scan state ids in shard/key order.
- `assignments_by_state.bin.xz`: xz-compressed state-id-order records, 20 bytes each for states0..7,256,375:
  - u32 shard (`0xffffffff` for root)
  - u32 keyhi (`0xffffffff` for root)
  - u32 zero padding
  - u64 keylo (`~0` for root)
- `shards.jsonl`: 593 shard records with decimal128 `[lo,hi)` boundaries and state counts.
- `summary.json`: schema summary.

## Validation and statistics

Before generation the canonical scan data validation was:

```text
target rows 7157240 rowmaskbad 0
assignmentbad 0
terminalMinParentKeyBad 0
```

Manifest statistics:

```text
states excluding root: 7256375
shards: 593
state_count min 7567, p50 12266, max 12288
largest indivisible single-key group: 3218
unassigned states: 0
parsed shard-count mismatches: 0
```

Important negative result: existing coloring cap12288 boundaries cannot be reused for scan coverage. Inserting all-state parent keys into those intervals gives extreme skew (maximum 4,681,059 states in one shard). Scan coverage needs these independent cutpoints or a jointly recomputed unified cutpoint family.

## SHA256 of xz artifacts

33709434ee5f0dbb6449278cc24ea97f85b8b721d2d5bfa1d6e308a2ac29ccaa  assignments_by_state.bin.xz
7b708f5e02536e53cfe823105736ec54073bb5fa9cbbe3136bd47229dae80d82  states_sorted_u32.bin.xz
da1bba90f90fe5dca95b3074c94c5891c5f1c21e929ee961a867048d01049c3f  shards.jsonl
c316984f3ee68641e74bff96ee89327f599af0b3921e2e176deafc88d274f6db  summary.json
