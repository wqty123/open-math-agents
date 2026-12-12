# Target parent-bucket audit

Date: 2026-12-12

## Method

Parsed:

- `/tmp/target_rows_sicm0001.bin` — 7,157,240 target rows. The first field is
  the child state id, not a parent bucket id.
- `/tmp/sicm0001_edges.bin` — 12,664,768 fixed 24-byte edge records.

For each target child state, found its unique type0 definition edge and grouped
target rows by the parent state id of that edge.

## Results

```text
target rows:             7,157,240
edge records:           12,664,768
target definition edges: 7,157,240
target reference edges:  5,229,153
multiple definitions:            0
definitional parents:    479,089
```

Definitional parent-bucket sizes:

```text
min      1
p50      7
p90     49
p99     79
max    217
```

No parent bucket exceeds 1024, let alone 8192:

```text
over1024 0
over2048 0
over4096 0
over8192 0
```

Largest buckets:

```text
217 211 208 206 198 193 193 186 183 183 183 181 179 179 172
172 171 169 167 166 166 165 164 164 163 163 161 157 157 157
```

Reference incidence:

```text
target rows with at least one reference edge: 2,775,483
target rows without reference edges:          4,381,757
maximum reference edges per target row:           239
```

## Interpretation

Parent buckets are small. Large production bitplane shards can therefore be
formed by bin-packing many complete parent buckets, without needing to split a
bucket. Width4096 or even width8192 remains compatible with parent-bucket
alignment in principle.

However, target rows alone do not carry parent provenance. Production shard
generation must join `target_rows_sicm0001.bin` with the type0 definition edges
from `sicm0001_edges.bin`; using the first target-row field as a parent id would
be wrong, since it is the child state id.

## Caveats

- This audit groups by the unique type0 definitional parent. It does not by
  itself prove that this is exactly the parent notion in the final reduction;
  that must be checked against `closureglue.lean` / `.H4.R2.H1.R1` when those
  sources are available.
- Reference edges are central to catalog membership. Their existence counts do
  not yet provide the required semantic permutation/reference closure.
