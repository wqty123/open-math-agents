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
   - superseded by `PaddingClassificationForward.lean`: witness permutations and `actPad` now use the true forward action; mixed pullback direction is historical only.

7. `NatPermFin6Equiv.lean`
   - natural permutation list → genuine `Fin 6` equivalence, with index alignment.

8. `UniversalStarGeometry.lean` / signed-compatibility artifacts
   - reusable structural interface summarized in `universal_star_interface_summary.md`.

9. `CliqueCoreRepresentatives.lean`
   - all 15 anchored cores kernel-checked for linearity, pairwise intersection, sizes3–5;
   - direct canonical block reindexing semantics validated;
   - incidence types, private vectors, exact `ty/rep index`, size/support/cost accounting all match;
   - standard forward `Fin 6` equivalence interface included.

10. `CorePaddingBridge.lean`
   - independently module-compiled here through temporary `E19m` wrappers;
   - block size `deg+private` and support `design length+sum private` interfaces verified.

11. `Order8CoverCounting.lean`
   - generic exact-cover edge counting;
   - order8 graph type totals and clique contribution coefficients;
   - end-to-end `exactCover_shape_count_equations` yielding the nine aggregate equations.

12. `Order8PointCliqueExtraction.lean`
   - point-clique family satisfies `ExactCover graphEdges` under linearity and intersection/adjacency alignment;
   - hcap removed by finite reflection `card_le_five_of_isOrder8Clique`;
   - end-to-end geometric extraction to aggregate equations verified.

13. `LinearPointCliqueIncidence.lean` and `CriticalSubgraph.lean`
   - incidence/private/cost/support semantic interfaces;
   - vertex-critical induced core existence and minimum-degree lower bound verified.

## Remaining composition obligations

1. Complete high-clique proofcert/transport for all fifteen cores; the kernel session owns the
   packed-transform/membership soundness side.  Representative-side validation is now closed.
2. Order8: connect critical-core structural classification (`C5 join K3`) to the finite graph
   instance used by extraction; generic tree soundness and the first bitmask semantic-reflection
   layer now exist, but executable-tree recursion reflection is still open.
3. Order8: finish recursive executable-tree reflection and viability soundness for the six
   exceptional search trees.  Pure incidence/cost/support arithmetic glue is now kernelized in
   `Order8ArithmeticGlue.lean`; shape-count↔incidence-profile bookkeeping is now also kernelized in `Order8CoverProfileGlue.lean`, leaving only the geometric derivation of incidence cap/cost/support inputs.
4. Order8/dense lowclique: package the final contradiction into the completeness reduction.

## Independent verification status

- PBD6 kernel bundle compile log: `pbd6_kernel_independent_compile.log`.
- `incidence_types_census` axioms verified here as official three.
- `saturation_cert` and `exact_rows_validation` verified as `[propext, Quot.sound]`.
