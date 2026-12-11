# DVWM0004 batch scan/edge index

Purpose: exact batch-level alignment metadata for full bitplane dataflow over the weighted candidate-major stream.

## File

- `/tmp/dvwm0004_batch_index.csv`
- sha256 `fec28cd331d3abd009e2ea0ba9cd1eddedc0d05813ba724a04aea88838e1aa8c`
- rows: 25,168 plus header, exactly `11 * (286+715+1287)` candidate batches

Columns:

```
lev,sz,cidx,mask,scan_start,active,edge_start,accepted
```

For each `(parent level, candidate size, lexicographic candidate index/mask)` in exact stream scan order:

- `scan_start`: cumulative number of cost-feasible scan lanes before this batch;
- `active`: number of cost-feasible parent lanes in this batch (`parentcost+cost(sz)≤23`);
- `edge_start`: cumulative number of accepted emitted stream edges before this batch;
- `accepted`: number of accepted emitted edges in this batch.

Independent consistency check:

```
batches                  25,168
sum(active)             398,250,710
sum(accepted)            12,666,227
prefix errors                     0
nonzero-active batches     20,592
```

This table does not replace semantic scan validation. It gives exact slicing offsets for bitplane chunks: scan decisions are indexed by cost-feasible scan lane, while DVWM/DVLM edge payload records are indexed by accepted edge ordinal.
