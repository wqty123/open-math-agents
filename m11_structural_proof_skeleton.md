# m11 triple-only structural proof skeleton

Status: active research draft, not a completed proof. The goal is a direct MAF theorem strong enough to make the Fournier forest condition vacuous or nearly vacuous, avoiding factorization and avoiding canonical enumeration of the 1,127,335 depth11 rows.

## Proved combinatorial lemmas

### Lemma 1: balanced coloring

Every linear triple-only exact5 configuration with 11 triples on at most13 vertices has a proper 5-coloring with at most3 triples in each color class.

Proof. In any proper coloring, same-color triples are pairwise disjoint, so a color class has at most4 triples (five would need15 vertices). If a color class `A` has4 triples, the other7 triples occupy the other four nonempty color classes, so one of those classes is a singleton `{Y}`. The four triples of `A` are pairwise disjoint, while `Y` has only3 vertices, so `Y` is disjoint from at least one `X∈A`. Move `X` to the singleton color. Repeat. ∎

Since exact5 forces all five colors to be used, the class-size partition is one of

```text
(3,2,2,2,2), (3,3,2,2,1), (3,3,3,1,1).
```

Same-color triples are disjoint, so support/outside sizes are exact:

| class size | support | outside vertices | maximum outside matching | hit incidences |
|---:|---:|---:|---:|---:|
| 1 | 3 | 10 | 5 | 10 |
| 2 | 6 | 7 | 3 | 6 |
| 3 | 9 | 4 | 2 | 4 |

### Lemma 2: support12 rainbow 4-star hub

Assume support12 and use a balanced coloring. Let `z` be the replication-zero vertex. For each color `c`, let `P_c` be the vertices other than `z` outside the color-`c` support. Then `|P_c|≥3`.

The family `P_c` has an SDR for any four colors. Indeed, for up to3 colors the union has size at least3. If the union for4 colors had size at most3, all four sets would be the same3 vertices; the other9 support vertices would lie in all four supports, hence have replication at least4, contributing at least36 large-block incidences, contradicting the total33.

Therefore `z` can be hit four times by distinct partners in four distinct colors. These edges are uncovered because `z` has replication0. This reduces the residual degree of `z` to8, so `z` can be the unique required saturated hub vertex.

Open technical part: confirm/formalize that hub edges incident to a replication-zero vertex are always in the peeled critical core. In all tested support12 rows they are.

## Correct degree targets

For triple-only rows, full pair degree is `12-2r` for replication `r`.

| replication | residual≤8 minimum hits | non-saturated hits |
|---:|---:|---:|
| 0 | 4 | 5 |
| 1 | 2 | 3 |
| 2 | 0 | 1 |
| ≥3 | 0 | 0 |

Thus two-hit r1 vertices are still saturated. A ≤2-saturated theorem must use the nonzero target degrees:

```text
non-exempt r0:5, exempt r0:4
non-exempt r1:3, exempt r1:2
non-exempt r2:1, exempt r2:0
```

Zero-saturation is the same formulation with no exemptions.

## Allocation/transport layer

A useful relaxation is incidence-capacity allocation. Assign each required hit `(v,c)` to a color not incident at `v`, with color capacities 10/6/4 according to class size. This model credits double coverage: one edge can supply two hit incidences.

Computational status with joint balanced coloring and corrected ≤2-saturated demand:

```text
1000/1000 random depth11 rows feasible
6139/6139 rows with zero-demand D0>=15 feasible
```

The raw adaptive-matchings capacity `|A_c|+|S_c|≤C` is much weaker and fails all high-demand rows; it should not be the main theorem.

A possible proof route is max-flow/min-cut. In the allocation network:

- source→vertex capacity `h_v`;
- vertex→color capacity1 when the color is not owned by the vertex;
- color→sink capacity 10/6/4.

For a cut with `y` colors on the source side, a replication-`r` vertex retains at least `max(0,5-r-y)` available colors outside those `y` colors. This gives an ownership-independent lower bound on the cut. The remaining arithmetic depends only on low-replication count patterns and the three balanced class partitions. Empirically the inequality has nonnegative margin for all observed depth11 replication categories, but a structural proof still needs the exact5/chromatic constraints that rule out unrealistic replication patterns such as very large `q`.

## Realization/matching layer

Allocation alone is not sufficient: one must realize each color's hit incidences by a matching in the outside-support pair graph while keeping pair edges distinct across colors.

Useful density facts after balanced coloring:

- In a size2 color, outside size is7. An outside r1 vertex has at least `6-2=4` uncovered partners among the other outside vertices; an outside r2 vertex has at least `6-4=2`.
- In a size1 color, the same bounds are7 and5.
- Size3 colors have outside size4 and should usually be spare capacity.

Low-low edge color-list lower bounds are independent of support size:

```text
r1-r1: at least3 colors
r1-r2: at least2 colors
r2-r2: at least1 color
```

Corrected computational evidence:

- using only low-low candidates, high-demand rows (`D0>=15`) still solve 6139/6139 under direct ≤2sat CP;
- random rows solve 789/790 support13 and 194/210 support12;
- allowing replication3 partners solves 1000/1000 random and all high-demand rows;
- low-low failure is concentrated in low-deficient rows, where demand is small and replication3 partners are available.

The low-count threshold is sharp empirically:

```text
support13: low>=5 robust; low=4 borderline; low=3 impossible for pure low-low
support12: q+r2>=4 robust; q+r2<=3 impossible for pure low-low because the r0 hub itself needs4 hits
```

## Current best proof architecture

### support12

1. balanced coloring (proved);
2. rainbow 4-star centered at `z` (proved modulo core-edge lemma), making `z` the first allowed saturated vertex;
3. choose partners preferentially among r1/r2 when possible;
4. finish residual r1/r2 demand by low-low or replication≤3 safe matching, allowing at most one further saturated vertex.

### support13

1. balanced coloring (proved);
2. use small color classes as primary capacity;
3. split by low count:
   - low≥5/6: dense low-low small b-matching;
   - low≤4: small demand, use replication3/safe partners;
4. allow at most2 saturated vertices, or prove zero-saturation in the generic dense case.

## Main remaining gaps

1. Prove the replication-count/chromatic inequalities needed by the allocation min-cut estimate.
2. Prove the color-wise realization lemma: allocated target vertices can be covered by matchings in dense outside-support graphs while keeping edges distinct across colors.
3. Handle the borderline support13 low=4 cases and support12 residual after the hub.
4. Formalize the core-edge lemma for replication-zero hub edges.
5. If using exact/forest rather than ≤2sat, characterize when saturated low-low residual graphs are forests; dense low-low graphs usually force the saturated set to be small.
