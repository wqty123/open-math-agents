# Clique core representatives audit

`CliqueCoreRepresentatives.lean` is a standalone rc0 artifact validating all 15 anchored high-clique cores against the padding representatives.

Validated kernel interfaces:

- each core's six blocks are pairwise intersecting, linear, and have sizes 3--5;
- under the table permutation, each core's exact-cover incidence types equal the corresponding `designOf ty`;
- the six private padding counts transported by `actPad` exactly equal the indexed `repsOf` row;
- `core_reppad_eq_indexed_rep` checks the exact `ty/rep index` table entry, not merely membership;
- `core_cost_support_viable` checks support≤13, cost≤23, and the divisibility lower-bound slack test;
- unified theorem: `core_matches_padding_rep`.

Important direction convention: the alignment table's `perm` is a canonical-order arrangement. Canonical coordinate `j` denotes input block `perm[j]`; therefore the forward input→canonical label map is the position of the input label in `perm`. It must not be interpreted as the forward value map `i ↦ perm[i]`. This is the convention consistent with both the tabulated incidence masks and `actPad`.

Cost/support values by core:

| core | block sizes | cost | support |
|---:|---|---:|---:|
|0|3,3,3,3,3,3|12|7|
|1|3,3,3,3,4,4|18|9|
|2|3,3,3,3,4,4|18|9|
|3|3,3,3,4,4,4|21|9|
|4|3,3,3,3,4,4|18|9|
|5|3,3,3,4,4,4|21|10|
|6|3,3,3,4,4,4|21|10|
|7|3,3,3,4,4,4|21|10|
|8|3,3,3,3,3,5|19|9|
|9|3,3,3,3,3,4|15|8|
|10|3,3,3,3,4,5|22|12|
|11|3,3,3,4,4,4|21|10|
|12|3,3,3,4,4,4|21|10|
|13|3,3,3,3,3,3|12|13|
|14|3,3,3,3,3,5|19|11|

All key theorem axioms are exactly `[propext, Classical.choice, Quot.sound]`; no `sorry`, `native_decide`, or added axioms.
