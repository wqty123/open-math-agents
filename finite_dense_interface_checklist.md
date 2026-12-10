# Finite dense interface checklist

Status after independent audits in this session.

## Completed kernel/semantic components

1. `CliqueExtraction.lean`
   - unordered six-clique → indexed six blocks;
   - pairwise nonempty intersections and pairwise linearity transferred.

2. `IncidencePBD.lean` (latest)
   - `incTypes A` exact-cover semantics;
   - `block_card_eq_incidentTypes_add_private`;
   - `incSet_eq_singleton_of_private`.

3. PBD6 kernel bundle
   - independently compiled here;
   - `incidence_types_census` rc0, axioms `[propext, Classical.choice, Quot.sound]`;
   - census output direction: input/incidence labels → canonical representative labels.

4. `PBD6ExactTypeAlignment.lean`
   - exact census node indices `[15,19,68,85,249,323,361,383,557,591]` match
     padding `designOf 0..9` in order;
   - checker axioms `[propext]`.

5. `IncidencePaddingCardBridge.lean`
   - direct theorem:
     `(A i).card = (D.filter fun q => e i ∈ q).card + (privateVertices A i).card`
     when `img e (incTypes A)=D`;
   - axioms official three.

6. `PaddingClassification.lean`
   - semantic reflected orbit witness for viable padding vectors;
   - caveat: `imageMask` forward on incidence masks, `actPad` pullback on private counts.

7. `NatPermFin6Equiv.lean`
   - natural permutation list → genuine `Fin 6` equivalence, with index alignment.

8. `UniversalStarGeometry.lean` / signed-compatibility artifacts
   - reusable structural interface summarized in `universal_star_interface_summary.md`.

## Remaining composition obligations

These are integration/proofcert obligations rather than missing classification mathematics:

1. Convert canonical design incidence counts `(D.filter fun q => e i ∈ q).card` into the list-valued
   `deg (designOf ty)` coordinate used by `PaddingClassification`.
2. Package the six private cardinalities as the canonical-order padding vector, with explicit
   permutation direction (`e` input→canonical; use `e.symm` or pullback where appropriate).
3. Feed the resulting vector and viability hypotheses into
   `exists_padding_witness_semantic`.
4. Map the resulting representative row to the corresponding finite core/proofcert input.
5. Complete high-clique proofcert/transport for all fifteen cores; the kernel session owns the
   packed-transform/membership soundness side.

## Independent verification status

- PBD6 kernel bundle compile log: `pbd6_kernel_independent_compile.log`.
- `incidence_types_census` axioms verified here as official three.
- `saturation_cert` and `exact_rows_validation` verified as `[propext, Quot.sound]`.
