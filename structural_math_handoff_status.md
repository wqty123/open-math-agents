# Structural mathematics handoff status

This note consolidates the artifacts produced or independently audited by this session.  It is
intended for the main session's collection pass.

## New Lean artifacts from this session

1. `UniversalStarGeometry.lean`
   - Proves disjointness of star petals in a linear triple system.
   - Proves sharp universal-star coverage:
     `petalUnion E x = univ.erase x` when center degree is `z` on `2z+1` vertices.
   - Proves non-center triples cannot use two endpoints of one petal.
   - Proves exact near-universal slack count `(n−1)−2z`.
   - Now also formalizes the GDD interface: same-petal pairs are absent from non-center blocks,
     and cross-petal pairs have unique non-center coverage under ambient unique pair coverage.
   - Axioms checked: `[propext, Classical.choice, Quot.sound]`.

2. `UniversalStarSignedCompatibility.lean`
   - Generalizes core13 signed compatibility to `z` petals.
   - Proves `(A∩B).card≤1` iff no two distinct coordinates have same-sign agreements.
   - Axioms checked: official three.

3. `Core13SignedCompatibility.lean`
   - Completed the fixed six-petal cardinality-level iff, closing the earlier one-way prototype gap.

4. `Core2IncidenceAudit.lean` and `Core10IncidenceAudit.lean`
   - Multi-private transport smoke tests through `IncidencePerm`.
   - Core10 covers same-index private-count2, the strongest small schema case.
   - These validate only the population-equality→global-permutation interface, not positive inversion.

5. `PBDTypeAlignment.lean`
   - Kernel-checkable alignment of computational padding types with handwritten labels.
   - Important nontrivial permutation: padding types `4/5/6` correspond to handwritten `D5/D6/D4`.
   - Directly identifying type4 with D4 would be a real integration error.

6. `NatPermFin6Equiv.lean`
   - Converts a natural-list permutation of `[0,1,2,3,4,5]` into a genuine finite equivalence.
   - Includes semantic alignment: the `i`th list entry is the image of the corresponding raw index.
   - Useful for consuming reflected padding witnesses at transport level.

## Independently compiled/audited artifacts from other sessions

- `PaddingClassificationReflected.lean`: rc0; representative exact-cover, reflected semantic padding
  witness, and original completeness certificate all match reported axioms.
- `CliqueExtraction.lean`: rc0; `enumSix_surjective`, `enumSix_pairwise_nonempty`, and
  `enumSix_linear` all have official axioms.
- `IncidencePBD.lean`: earlier exact-cover interface independently compiled.

## Mathematical audits/memos

- `universal_star_signed_transversal_audit.md`
  Exact universal-star reduction, parity caveat, palette correlation, and caveats.

- `signed_transversal_edge_coloring_literature_audit.md`
  No existing exact edge-coloring shortcut for signed transversals.  Obszarski–Jastrzębski still
  list generalized-Vizing-type bounds as open for larger degree; k-partite list-coloring hits are
  vertex-coloring results and do not apply directly.

- `reed_compression_parameter_audit.md`
  Quantifies how epsilon-Reed compresses the hard maximum-degree interval.  First-order estimate:
  hard core shifts from `z>n/3` to roughly `z>0.362n`; surviving high-critical examples are forced
  to be substantially star-like.

## Critical caveats

1. Exact-low vertices are not guaranteed in an arbitrary critical graph.  Gallai explicitly allows
   the low-degree subgraph to be empty.  The terminal-shell route therefore cannot assume a low
   component; all-high/full-STS-like cases remain separate.
2. Full STS exact `q≤v` is not a known trivial theorem.  Cyclic STS results and asymptotic bounds
   do not solve the general exact case.
3. The universal-star reduction is structurally real but does not bypass generalized Vizing; it
   isolates a correlated list-edge-coloring problem.
4. Kernel session reports `incidence_types_census` rc0: arbitrary six-block linear/pairwise
   families are S6 relabelings of the ten canonical exact-cover types.  Exact terminal rows align
   directly and in order with padding `designOf 0..9` (`PBD6ExactTypeAlignment.lean`), so the
   census→padding type-index interface is closed.
5. Padding action direction is subtle: `imageMask` is forward but `actPad` is pullback.  Final
   transport must explicitly invert or interpret it as pullback; see `padding_action_direction_audit.md`.

## Suggested priority for main session

The shortest finite integration path is now:

```text
CliqueExtraction
→ IncidencePBD incTypes
→ census completeness (592-node or handwritten formalization)
→ PaddingClassification reflected semantic witness
→ PBDTypeAlignment fixed permutation table
→ NatPermFin6Equiv / IncidencePerm transport
```

The longest mathematical blocker remains exact high-replication rank3 coloring; universal-star and
epsilon-Reed only compress/stratify it.
