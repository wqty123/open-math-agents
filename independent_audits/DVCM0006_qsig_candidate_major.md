# DVCM0006 qsig candidate-major prototype

Status: implementation prototype, not the primary semantic anchor. The primary frozen certificate remains parent-major `DVFC0006`; this stream has exactly the same states, edges, filters, and correctness interface but emits edges in candidate-major order to support bit-sliced kernel control flow.

## Exact files

- stream `/tmp/dvfec_qscm0006.bin`
- raw size `28,397,992`
- raw sha256 `5fd5b68eb318d5279b9a18045bb436f7280a7f02fbf9c5f4271fa33bfe83543c`
- independent validator `/tmp/validate_dvfec_qscm.cpp`
- replay result `VALID states 7256376 edges 9255517 types 7256375,121287,1877855 scanstates 1147086 candidates 398250710 legal 85550529`

## Format

Same header and edge record encoding as `DVFC0006`, except magic is ASCII `DVCM0006`:

- type 0: definition, one byte, implicit next state;
- type 1: identity reference, `u24` child;
- type 2: permutation reference, `u24` child plus 52-bit packed permutation in 7 little-endian bytes.

State ordering is still first-discovery implicit-definition order, and all references are backward. Level counts are unchanged.

## Scan/emission order

For each parent level `lev=0..10`:

1. collect already discovered states of that exact level in increasing state index;
2. for each candidate size `sz=3,4,5`;
3. for each candidate mask in the fixed lexicographic combination order;
4. scan parents in increasing state index, skipping the candidate only when `parentcost+cost(sz)>23`;
5. emit one record for every legal candidate accepted by the exact qsig filter.

Thus the primary batching dimension is `(lev,sz,candidate mask)`. Within one batch, all parent scans use the same candidate mask, which is the intended bit-sliced kernel control flow.

## Mathematical filter

The weighted primary hitmax expression is exact for qsig primary because the weight is `5|u|`:

```
candidate_primary = parent_endpoint_degree_sum(candidate) + 6*sz
maximum_existing_primary = parent_max_primary + (candidate intersects any parent-max line ? 1 : 0)
```

Only candidates passing this exact primary comparison need the qsec tiebreak. The qsec tiebreak uses the formally proved parent-side increments in `QSIGIncremental.lean`.
