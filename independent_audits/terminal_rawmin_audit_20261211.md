# Independent audit notes: terminal rows and raw-min scan (2026-12-11)

## Dense terminal artifact core0/T12

Independently recompiled all 32 generated chunks from `terminal_core0_t12_artifact.tar.gz` with `lake env lean`.
All 32 `terminalChunkOK` theorems compile rc0 and report exactly `[propext]`; no errors. Chunk ranges are contiguous and cover `[0,4454)`.

Semantic audit of the supplied `PackedTerminal/SatTarget/Sat/Bridge/TargetViability` chain:

- exact-target viability arithmetic is directionally correct: block support gain is bounded by triples, cost splitting over `H \ W` is valid, and bit-level `quickViable` matches insertion-state support/cost.
- type0 positional orientation is correct: original uncovered edge `{u,v}` becomes `{p[u],p[v]}` after the positional permutation and has round-robin color `(p[u]+p[v]) mod 13`; block-edge constraints are equivalent in either coordinate system.
- dense terminal entries currently only mean “valid type0 row vs absent”; they do not distinguish type0/type1. This is acceptable only for target/core combinations with zero type1 rows.
- core0/T13 still has four type1 rows and is not covered by the current dense format.
- generated chunks are not formally integrated with the semantic bridge: they use copied executable definitions rather than the same constants. Copies also differ implementationally (`%32` versus bitwise `&&&31`, `testBit` versus shift arithmetic), so even a textual-copy argument is insufficient. A shared no-import `TerminalCompute` module imported by both the semantic bridge and generated chunks is the correct fix.

## Raw-minimum order-8 cost-21 scan

Independently recompiled the updated `Order8RawMinCost21Cert.lean` and `Order8RawMinSemantic.lean`.
Observed axioms match the authors' claims:

- `rawmin_cost21_scan_valid`: `[propext]`
- `rawmin_cost21_node_count`: no axioms
- chooser invariant theorems: `[propext, Quot.sound]`
- `core21ViableSound`: `[propext, Classical.choice, Quot.sound]`

The chooser specification is sufficient for exact-cover soundness because minimality is only a heuristic; the oracle only needs some uncovered edge. The viability proof correctly treats `lcost` as a digitwise-monotone lower-cost bound rather than exact geometric cost.

Two invariants must remain explicit in final ONode-to-semantic-tree assembly:

1. `cov ≤ fullEdges`; otherwise the sentinel theorem only implies low edge bits 0..22 are covered, not equality with `fullEdges`.
2. packed incidence addition must be inductively identified with the semantic accumulator using the no-carry digitwise bound. The executable validator does not itself detect carries.
