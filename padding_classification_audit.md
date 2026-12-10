# PaddingClassification independent audit

`PaddingClassification.lean` independently compiles in the pinned v4.33.1 project with rc0.
Its final checker theorem reports:

```text
'E19PaddingClassify.paddingClassificationChecked_true' depends on axioms: [propext]
```

No `sorry`, `native_decide`, or extra axioms appear in the artifact.

## What is already kernel-verified

- `witnessTable_ok`: all61 explicit witness rows pass type bounds, permutation/automorphism,
  padding action, representative membership, and viability checks.
- `coverage_ok`: for each of the10 encoded PBD types, every bounded Cartesian padding vector
  that survives cost/support/viability has a row in the witness table.
- `paddingClassificationChecked_true`: conjunction of the two.

This is substantially stronger than an external enumeration note: finite padding completeness
is already inside the Lean kernel.

## What is not yet reflected

The artifact is still Boolean/computational.  The missing reflection chain has three separate
steps:

1. **Enumeration reflection.**  If an abstract six-coordinate padding list satisfies the block
   size bounds, prove it is a member of `padsFor degs` for the relevant type.
2. **Coverage reflection.**  Use `coverage_ok` to turn membership + `viable=true` into
   `hasWitness ty pad=true`.
3. **Witness semantics.**  Unfold a witness row into an actual `Fin 6 ≃ Fin 6` (or at least a
   validated permutation list with inverse/action lemmas), proving that the input padding vector
   is the automorphism image of a tabulated representative.

Only after these steps does the theorem become the mathematical positive-inversion proposition
needed by the fifteen-core transport interface.  It also still needs decoding lemmas connecting
natural design masks/lists to the `Finset (Fin 6)` incidence types produced by `IncidencePBD`.

## Integration risk

`decide +kernel` is used for the finite scan, but the resulting theorem is kernel-checked and
axiom-clean.  The principal formalization risk is therefore not computation trust; it is the
semantic bridge from list/mask arithmetic to incidence geometry.
