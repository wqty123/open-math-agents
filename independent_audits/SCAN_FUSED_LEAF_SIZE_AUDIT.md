# Scan/fused leaf size audit

Date: 2026-12-13

## Question

Could the 585 coloring leaves become fused scan+coloring leaves under the current
cap12288 key intervals, or under smaller caps such as 6144/4096?

## Exact scanstream distribution by coloring-leaf interval

The v4 scanstream has 79,098 nonzero-internal scan nodes and 2,455,025 internal
witnesses. Witness entries are per internal scan edge, not per dense row. Routing
all scanstream evidence into every coloring leaf key interval gives:

| coloring row cap | witnesses/leaf mean | p50 | p90 | p99 | max | max scan nodes | max parent lines |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4096 | 2783.5 | 1076 | 4921 | 18625 | 1285807 | 46022 | 408005 |
| 6144 | 4185.9 | 1669 | 7507 | 27379 | 1285807 | 46022 | 408005 |
| 12288 | 8393.2 | 3515 | 18079 | 53551 | 1285807 | 46022 | 408005 |

The maximum does not improve when row cap decreases: it is a keyspace hotspot of
scan parents, not a function of dense row count. The same hotspot is in support12
(shard275 cap4096, shard183 cap6144, shard91 cap12288). Since support12 and
support13 reduction trees each cover the full keyspace, leaf-local embedding also
duplicates the scanstream twice across the two trees.

## Size conclusion

Full scanstream cannot be fused into current coloring leaves. The worst leaf is
megabyte-scale before coloring evidence. Reducing row cap does not solve the
hotspot and increases fixed Lean import cost through more leaves.

Even under the independent scan-oracle DAG, simple worst-sharp scan-shard budget
measured by the kernel line is:

```text
222738 payload + 99822 bitplane semantic layer + 33331 SI semantic layer
= 355891 bytes
```

Representative coloring leaf artifacts are already around 441-456KiB after
rankmux/DCE. Naive fusion would therefore be around 800KiB even before hotspot
effects, far above a 420KiB gate.

## Replay measurements

Valid-child microprototypes using real shard0 root stream data:

```text
naive list perm lookup, first 20 low-id witnesses:   rc0  8.88s RSS 7154428KiB
naive list perm lookup, first 100 low-id witnesses:  rc0  9.58s RSS 7243856KiB
naive list perm lookup, first 500 low-id witnesses:  rc0 17.11s RSS 8637476KiB
balanced binary permAt, high-id 500 witnesses:       rc0 10.27s RSS 7554252KiB
naive list perm lookup, same high-id 500 witnesses:  killed after >52s and >17GB RSS
```

The binary lookup test used the custom prototype in
`scanstream_v4_validproto/ScanStreamV4Micro500BinProto.lean`. It establishes that
the witness dictionary format can stay, but production Lean generation must emit a
balanced lookup or another non-linear access representation rather than `List.getD`.

These numbers include the fixed Mathlib/import baseline and use the trivial root
parent, so they are lower bounds for full scan replay. A cap16384 scan shard has up
to2515 scan nodes, hence about 5.75 million candidate positions before bitplane
filtering. No production bitplane replay measurement exists yet.
