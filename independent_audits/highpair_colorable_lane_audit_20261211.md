# High-pair-degree five-colorable lane audit

## New Lean artifact

`LowcliqueColorableMasterSplit.lean` compiles rc0 with axioms only
`[propext, Classical.choice, Quot.sound]`.  It proves:

1. `h4PackagedColoringExists_of_fiveColorable_pairDegree_le_seven` —
   a proper five-coloring of large blocks plus `pairDegree_S(v)≤7` for all `v`
   gives exactly the packaged-coloring existential forbidden by H4 (`k=5`).
2. `exists_pairDegree_ge_eight_of_fiveColorable_of_not_h4Packaged` —
   therefore, in the five-colorable lane under the H4 negative hypothesis, some vertex has
   `pairDegree_S(v)≥8`.
3. `noFiveColoring_or_exists_pairDegree_ge_eight` — master dichotomy:
   non-five-colorable critical-core lane or high-pair-degree colorable lane.
4. `pairDegree_add_large_excess_eq_twelve` — exact complete-coverage identity
   `pairDegree_L(v) + Σ_{B large, v∈B}(|B|-1) = 12`.
5. `largeReplication_le_two_of_pairDegree_ge_eight` — high `S`-pair-degree implies at most two
   large blocks through `v`.

Important correction to the informal audit equation: the exact identity is weighted by
`|B|-1`; `2r+p=12` is exact only when all large blocks through `v` are triples.  In general
`2r+p≤12`, which is still enough for `r≤2`.

## Local structural cases

Because `S⊆L`, `pairDegree_S(v)≥8` implies `pairDegree_L(v)≥8`.  Let `r` be the number of
large blocks through `v`, and write `p=pairDegree_L(v)`.  The exact identity gives:

| case | forced local shape | `p` | labeled local backbones, `v` fixed |
|---|---|---:|---:|
| `r=0` | no large block contains `v`; support of large blocks is exactly the other 12 vertices | 12 | 1 orbit |
| `r=1` | one block of size `s∈{3,4,5}` through `v` | `13-s` = 10/9/8 | 66/220/495 labeled, one orbit per size after relabeling |
| `r=2` | two triples through `v`, otherwise disjoint | 8 | 1485 labeled, one orbit after relabeling |

For `r=2`, the weighted sum is at least `2+2=4`; since `p≥8`, equality is forced, so both
blocks must be triples and `p=8` exactly.  Also `pairDegree_S(v)=8` and every incident pair
block of `L` must survive in `S`.

## Residual enumeration scale

Fix `v=12`.  Large blocks not in the backbone cannot contain `v`.  Before cost/support/color
constraints there are 1507 size-3/4/5 candidate blocks on the other vertices: 220 triples,
495 quadruples, 792 quintuples.  Linearity against the backbone reduces candidates as follows:

| backbone type | candidates linearly compatible with backbone | remaining cost budget |
|---|---:|---:|
| `r=0` | 1507 | 23 |
| `r=1`, backbone triple | 1332 | 21 |
| `r=1`, backbone quadruple | 1074 | 18 |
| `r=1`, backbone quintuple | 798 | 14 |
| `r=2`, two triples | 1166 | 19 |

Thus the local backbone classification is tiny, but a naïve residual exact-cover enumeration is
not small.  The useful strong filters are: cost≤23, support 12/13, large-block count 6–11,
five-colorability monotonicity (every prefix of a five-colorable intersection graph is
five-colorable), and the degree-13 peeled-core condition.  A completeness enumeration should use
vertex relabeling/stabilizers; labeled enumeration without canonical reduction will explode.

## Existing positive rows are not the colorable lane

The 355 already kernel-certified terminal rows all have χ=6 large-block intersection graphs
(241 critical rows or 114 one-triple extensions).  They validate the critical-core/terminal
constructive side, but they do not enumerate or close the present five-colorable high-pair lane.
The support-12 `r=0` examples show that high pair degree itself does not contradict H4 and does
not make the problem vacuous; those examples are handled there by round-robin certificates despite
not being five-colorable.
