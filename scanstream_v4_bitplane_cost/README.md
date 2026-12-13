# Bitplane candidate-size and insertion-cost canary

Positive control: `BitplaneCost4096Bench.lean` validates candidate cardinality (3/4/5)
and insertion-cost accumulation (`parent cost + candidate cost <= 23`) for the same
4,096 real type0 scan insertions used in the intersection canary. Candidate cardinality
is computed by a bit-sliced 4-bit incrementer over 13 lane-varying vertex planes.
Insertion cost is computed by bit-sliced 5-bit addition of parent-cost planes and
candidate-cost planes; values 24..31 are rejected by bits 4 and 3.

Measured with lightweight `E19m.TerminalCompute` imports:

```text
positive 4096 lanes: rc0 0.36s RSS499728KiB, source 20052B
negative 4096 lanes: correctly rejected (`violations = 0` false), 0.29s RSS500588KiB
```

The negative control corrupts lane0 in both the parent-cost high bits and three extra
candidate vertices, so it exercises rejection without distinguishing which component
fired first.

This is a kernel-compute canary only. Production still needs recursive derivation of
parent-cost planes, semantic reflection to `validBlocksBits`/scan insertion correctness,
type1/type2 permutation handling, key validation, row reconstruction, and the backward
no-omission bridge. Together with the intersection canary it shows that the arithmetic
and legality parts of scan validation are lane-bitplane feasible; it is not a proof of
scan completeness.
