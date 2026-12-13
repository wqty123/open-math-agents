# Bitplane intersection-validation canary

Positive control: `BitplaneIntersection4096Bench.lean` validates pairwise intersection
cardinality at most one for 4,096 real type0 scan insertions. Parent rows are encoded as
13 vertex planes for each of 11 possible line slots; candidate masks are encoded as 13
vertex planes. Violations are accumulated purely with Nat `&&&`/`|||` lane operations.

Measured with lightweight `E19m.TerminalCompute` imports:

```text
positive 4096 lanes: rc0 0.91s RSS561308KiB, source 92783B
negative 4096 lanes: correctly rejected (`violations = 0` false), 1.00s RSS563912KiB
```

The negative control sets two artificial parent-row incidence bits in lane0, forcing a
two-vertex intersection with candidate `0x7`.

This canary covers only intersection legality. It does not yet validate candidate
cardinality, insertion cost, row reconstruction, type1/type2 permutations, key routing,
or scan no-omission completeness. Its purpose is to show that lane-bitplane validation
avoids the scalar per-edge kernel blowup: list-based and packed-single-Nat fused scalar
variants both reached roughly 8-9GB after 35-40s for 10k edges without completing.
