# Fused-leaf scan-closure size audit

This audit concerns route B from the OMA integration discussion: putting scan-generation
evidence and coloring evidence in the same logically independent proof file so the finite
catalog witness is constructively shared.

It does **not** contradict the earlier negative full-scanstream fusion audit. The full
scanstream contains all internal quickScan events and has a megabyte-scale hotspot under
coloring key intervals. The hybrid/minparent ancestor closure considered here is much
smaller because it keeps only one generation chain per terminal row plus selected
reference shortcuts.

## Input artifacts

Measured directly from the generated production evidence under
`/tmp/e19scanprod/manifest_cap{4096,12288}/hybrid_evidence_v3/`.

The v3 record format is the 24-byte minimum-parent/hybrid node record. The essential
metadata lower bound used here is:

```text
4 bytes per node:
  parent slot about 15 bits + insertion candidate 13 bits + edge type/tag bits
plus 8 bytes per type2 node for the Lean 5-bit permutation word
```

This is a lower bound on information content, not a complete Lean encoding. The memoized
row-build prototype shows that packing such bitstreams into hexadecimal 64-bit limbs
costs about 2.5x in source characters once hex digits, commas, whitespace, and small
decoder overhead are included. For example, shard584's essential lower bound is about
47.3KiB and the independent kernel-side Lean metadata estimate was 109.9KiB.

## Measured hybrid closure distribution

### cap4096, 1764 shards

```text
nodes            mean 4913.5  p50 4468  p90 6083  p99 7321  max 10605
essential bytes  mean 21924.6 p50 19092 p90 28064 p99 31784 max 56812
binary bytes     mean 134249  p50 123556 p90 162248 p99 192140 max 271000
Lean projection  mean about 55KiB, worst about 142KiB
```

### cap12288, 585 shards

```text
nodes            mean 14425.9 p50 13216 p90 17471 p99 20336 max 27476 (shard202)
essential bytes  mean 64550.3 p50 56936 p90 82104 p99 90804 max 152720 (shard202)
binary bytes     mean 395255  p50 365796 p90 468536 p99 537308 max 708200
Lean projection  mean about 161KiB, worst about 382KiB
```

Totals for cap12288 hybrid v3:

```text
nodes 8439138
type0 7389413
type1 549056
type2 500669
```

Reference points:

```text
shard584 cap12288: nodes11821 type0 11808 type1 11 type2 2 essential47300 binary314068
shard202 cap12288: nodes27476 type0 20255 type1 1869 type2 5352 essential152720 binary687968
```

## Fused-leaf size interpretation

The kernel-side shard584 fused model was:

```text
scan metadata Lean literal         109917B
coloring leaf total                 386877B
raw target-row literal removed     -217820B
mixed bitplane semantic closure      99822B
SI scalar reflection closure          33362B
fused total                          412224B
```

Using that model, the cap12288 worst shard202 is approximately:

```text
382KiB scan metadata projection
+ about 169KiB non-row coloring evidence (if not reduced)
+ about 133KiB semantic closure
= about 684KiB
```

Thus cap12288 route B cannot fit a 512KiB proof-file gate without much stronger compression.

At cap4096 the worst scan metadata projection is about 142KiB. Even if the non-row
coloring evidence is pessimistically kept at 169KiB, the fused worst is roughly:

```text
142 + 169 + 133 = about 444KiB
```

If the non-row coloring evidence scales with row count to roughly 91KiB, the worst is
roughly 366KiB. Therefore cap4096 route B is potentially compatible with a 512KiB gate,
but not with a 420KiB gate. The mean fused size is plausibly in the 280-360KiB range,
depending on coloring compression.

## Consequences

1. Reducing the row cap does help route B, because the evidence is per-terminal-row
   ancestor closure rather than the full scan event stream. This differs from the earlier
   full-scanstream hotspot analysis.
2. The cost of cap4096 is 1764 logically independent leaves rather than 585. Fixed
   Lean/import and semantic-layer costs are therefore tripled.
3. Route B is not viable at cap12288 under 512KiB on the worst shard.
4. Route B may be viable at cap4096 under 512KiB, but not under 420KiB unless either
   scan metadata or coloring/semantic evidence is compressed beyond the currently measured
   encoding.
5. These are size estimates only. They do not settle the scan-completeness semantic bridge
   or the exact terminal/catalog generation certificate.
