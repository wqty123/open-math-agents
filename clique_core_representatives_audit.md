# Clique core representatives audit

`CliqueCoreRepresentatives.lean` is a standalone rc0 artifact validating all 15 anchored high-clique cores against the padding representatives.

Validated kernel interfaces:

- each core's six blocks are pairwise intersecting, linear, and have sizes 3--5;
- under the table permutation, each core's exact-cover incidence types equal the corresponding `designOf ty`;
- the six private padding counts transported by `actPad` exactly equal the indexed `repsOf` row;
- `core_reppad_eq_indexed_rep` checks the exact `ty/rep index` table entry, not merely membership;
- `core_cost_support_viable` checks support≤13, cost≤23, and the divisibility lower-bound slack test;
- `core_reordered_incTypes_match` and `core_reordered_private_padding_match` check the direct block-reordering semantics without automorphism witnesses;
- `core_canonical_block_card_eq_deg_add_rep`, `core_canonical_support_card_eq_design_length_add_sum_rep`, and `core_canonical_cost_eq_padding_cost` check the exact size/support/cost meaning of the padding representative;
- the unified theorem now includes those size/support/cost equations as well;
- unified theorem: `core_matches_padding_rep`.

Important direction convention: the alignment table's `perm` is a block reordering, not a padding-automorphism witness. Canonical block `j` is original input block `perm[j]`. The artifact now kernel-checks this direct semantics through `coreCanonicalBlocks`: reordered incidence types and private vectors are exactly the representative rows. For the census-interface theorem `core_incTypes_match_img`, the induced forward input→canonical label permutation is the position of an input label in `perm`; this induced label permutation must not be confused with the independent automorphism witnesses in `PaddingClassificationForward.lean`.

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


## Padding-orbit target alignment

`core_canonical_padding_witness_target` now packages the representative side in exactly the
shape of `CoreExactSupport.exists_enumSix_padding_witness`: a design automorphism `perm`, a
representative row `rep`, exact forward padding transport, and `rep ∈ repsOf ty`.

Direction distinction: `coreForwardPerm` / `corePerm` are input-to-canonical census reindexing
data.  They are not the design-automorphism orbit witness used inside the canonical padding
classification.  In the canonical representative frame the identity automorphism already maps
private padding exactly to the tabulated representative row, which is what the theorem verifies.
