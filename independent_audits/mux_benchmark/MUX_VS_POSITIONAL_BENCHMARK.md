# Bitplane mux vs positional extraction benchmark

Date: 2026-12-12

## Question

For a catalog table of `B=64` entries and 6 lane-varying index bitplanes, compare:

1. bitplane mux tree producing all 13 output bitplanes plane-wise; versus
2. scalar positional/per-lane extraction and table lookup.

This is the comparison requested for the production canary gate.

## Benchmark shape

- widths: 512, 1024, 2048, 4096 lanes
- 64-entry table of 13-bit values
- 6 input index bitplanes
- mux benchmark computes all 13 output bitplanes and checks exact equality with
  precomputed expected bitplanes by `by decide`
- positional benchmark only computes a scalar checksum of per-lane table values
  by `by decide`; it does not materialize output bitplanes

The comparison is therefore generous to positional extraction. In production it
would need additional work to reconstruct bitplanes or lane-local states.

## Results

`/usr/bin/time` user time and max RSS. `net` subtracts the corresponding base
file containing the same literals and definitions but no substantial checker.

| width | base user/maxrss | mux user/maxrss | mux net user/rss | positional user/maxrss | positional net user/rss |
|---:|---:|---:|---:|---:|---:|
| 512 | 1.10s / 1.668GB | 1.32s / 1.701GB | 0.22s / 0.033GB | 2.05s / 1.798GB | 0.95s / 0.130GB |
| 1024 | 1.03s / 1.666GB | 1.37s / 1.703GB | 0.34s / 0.037GB | 3.49s / 1.915GB | 2.46s / 0.249GB |
| 2048 | 0.99s / 1.666GB | 1.30s / 1.701GB | 0.31s / 0.035GB | 5.06s / 2.138GB | 4.07s / 0.472GB |
| 4096 | 1.12s / 1.664GB | 1.61s / 1.705GB | 0.49s / 0.041GB | 9.70s / 2.594GB | 8.58s / 0.930GB |

Elapsed times are slightly higher than user times but show the same pattern.

## Interpretation

Bitplane mux is the clear winner.

- Mux incremental cost is nearly flat from 512 through 4096 lanes: roughly
  0.2-0.5 CPU seconds and 33-41MB over baseline.
- Positional extraction scales essentially linearly in lane count and reaches
  about 8.6 CPU seconds and 0.93GB incremental at width4096, despite only
  computing a checksum.
- At width512 the mux file peak RSS is about 1.70GB. Most of that is the Lean /
  import baseline (~1.67GB here), not the mux computation itself.

## Recommendation

Lock the bitplane mux tree design for catalog lookup. Do not use scalar
positional/per-lane extraction in kernel computation. Positional data may remain
as untrusted witness/hint metadata, but validation should use plane-wise muxed
catalog rows plus bitwise equality/difference checks.

## Caveats

- This benchmark used the recurring periodic index pattern generated in
  `gen_muxbench_any.py`, not production witness data. Bitwise big-Nat cost is
  largely data-independent, so this should not materially affect the comparison.
- The mux tree implemented here recursively recomputes table splitting per
  output bit. A production implementation can likely improve constants further
  by sharing selector masks or muxing several output bits together.
- These are raw computation benchmarks, not complete semantic reflection files.
