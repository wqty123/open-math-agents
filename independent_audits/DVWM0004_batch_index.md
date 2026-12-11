# DVWM0004 batch scan/edge index

Purpose: exact batch-level alignment metadata for full bitplane dataflow over the weighted candidate-major stream.

## File

- `/tmp/dvwm0004_batch_index.csv`
- sha256 `1cec106161e8ce20e09d71f7a901ab30f41f9c43c46e61fe2ab3a27c500791ac`
- rows: 25,168 plus header, exactly `11 * (286+715+1287)` candidate batches

Columns:

```
lev,sz,cidx,mask,scan_start,active,edge_start,accepted,def_start,defs,ref_start,refs,perm_start,perms
```

For each `(parent level, candidate size, lexicographic candidate index/mask)` in exact stream scan order:

- `scan_start`: cumulative number of cost-feasible scan lanes before this batch;
- `active`: number of cost-feasible parent lanes in this batch (`parentcost+cost(sz)≤23`);
- `edge_start`: cumulative number of accepted emitted stream edges before this batch;
- `accepted`: number of accepted emitted edges in this batch;
- `def_start/defs`, `ref_start/refs`, `perm_start/perms`: cumulative start and per-batch count for definition edges, all reference edges, and nonidentity permutation references respectively.

Independent consistency check:

```
batches                  25,168
sum(active)             398,250,710
sum(accepted)            12,666,227
prefix errors                     0 for all five sequences
nonzero-active batches     20,592
```

This table does not replace semantic scan validation. It gives exact slicing offsets for bitplane chunks: scan decisions are indexed by cost-feasible scan lane; edge type lanes by accepted edge ordinal; child-index lanes by reference ordinal; permutation lanes by nonidentity-reference ordinal. Final totals are definitions 7,256,375, references 5,409,852, and nonidentity references 3,805,636.
