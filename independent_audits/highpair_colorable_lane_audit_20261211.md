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

## Decisive scale test: STS(13) subfamilies

A cyclic STS(13) exists with base blocks `{0,1,4}` and `{0,2,7}` developed modulo 13.
Fix vertex `0` and take the 20 triples avoiding it.  Every subset of `m∈[6,11]` triples gives a
linear large-block system with:

- support exactly the other 12 vertices, hence the high-pair case `r=0`, `pairDegree_L(0)=12`;
- cost `2m≤22` and completed family size `78-2m≥56`;
- large-block count `m∈[6,11]`, block size 3, support 12;
- the negative Theorem-C-shaped H4 condition automatically, because for triples the required
  inequality would be `2m+2K≤11`, impossible for `m≥6`, `K≥1`.

Exhaustive evaluation of all 762,926 such subsets found:

| `m` | subsets | 5-colorable large graph | peel-13 core exists | both H4-side valid |
|---:|---:|---:|---:|---:|
| 6 | 38,760 | 38,760 | 38,760 | 38,760 |
| 7 | 77,520 | 77,520 | 77,520 | 77,520 |
| 8 | 125,970 | 125,970 | 125,970 | 125,970 |
| 9 | 167,960 | 167,960 | 167,960 | 167,960 |
| 10 | 184,756 | 184,732 | 184,756 | 184,732 |
| 11 | 167,960 | 167,639 | 167,960 | 167,639 |
| total | 762,926 | 762,581 | 762,926 | 762,581 |

Every peeled core also retained a vertex of `S`-pair-degree at least seven, so these are genuine
five-colorable high-pair H4 instances, not merely geometric approximations.

Canonicalizing the labeled subsets by vertex relabeling (before color filtering) gives:

| `m` | labeled subsets | canonical keys |
|---:|---:|---:|
| 6 | 38,760 | 199 |
| 7 | 77,520 | 925 |
| 8 | 125,970 | 4,336 |
| 9 | 167,960 | 15,330 |
| 10 | 184,756 | 32,499 |
| 11 | 167,960 | 42,198 |
| total | 762,926 | 95,487 |

Only 345 labeled subsets are non-5-colorable, so they can account for at most 345 canonical keys.
Thus there are at least **95,142 distinct vertex-isomorphism classes of five-colorable full-H4
high-pair instances already inside this one highly symmetric STS(13) subfamily**.

A separate naive labeled fixed-`v` exact-cover prototype for the `r=2` case hit its 20,000,000-node
cap before finishing; even within those explored nodes it had already counted 19,534,597
cost/support-valid colorable large-system prefixes/configurations.  This is only a lower-bound scale
indicator, but it agrees with the STS test.

## Consequence

The five-colorable high-pair lane is **not small and cannot be closed by terminal-style row
enumeration** without a new structural reduction.  Even a heavily restricted subclass has about
95k non-isomorphic instances.  The viable direction is a direct constructive coloring theorem —
most plausibly a round-robin/permutation-plus-Hall theorem — or a reduction showing that these
instances are impossible for a reason not yet visible.  They cannot simply be enumerated like the
355 critical/extension terminals.

Preliminary random sampling of these STS subfamilies shows round-robin witnesses are common:
with only 200 random permutations, 50/50 samples at orders 10 and 11 hit a witness, and 47–48/50
at orders 6–8.  This supports the constructive round-robin direction rather than exclusion.
