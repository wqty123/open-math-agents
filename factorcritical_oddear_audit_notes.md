# Factor-critical connected order11 complements and odd-ear census audit

## Published critical-graph theorem

For the connected order11 branch there is a direct published structural theorem.  Stehlík,
*Critical graphs with connected complements* (JCTB, 2003), proves:

> If `x` is any vertex of an indecomposable `k`-colour-critical graph `G`, then `G−x` has a
> `(k−1)`-colouring in which every colour class contains at least two vertices.

Let `G` be an exact6-critical order11 block-intersection graph whose complement `H` is connected.
Here `k=6` and `|V(G)|=11=2k−1`.  For every vertex `x`, `G−x` has exactly10 vertices and a
5-coloring whose color classes all have size at least2; hence every class has size exactly2.
Color classes in `G` are cliques in `H`, so this is a perfect matching of `H−x`.  Therefore:

> Every connected order11 exact6-critical complement `H` is factor-critical.

This covers triangle-free and triangleful complements uniformly.  No triangle-hitting or geometric
assumption is needed.  It is the equality case of Gallai's connected-complement bound.  The later
`r`-bounded cover-critical formulation is compatible, but the simpler Stehlík theorem is already
sufficient here.

Independent computational confirmation over the complete connected exactcritical order11 census:

```text
connected exactcritical order11 complement types: 31,477
factor-critical:                                  31,477
failures:                                              0
triangle-free subset:                             17,828
triangleful subset:                               13,649
```

## Odd-ear decomposition semantics

Lovász's theorem says factor-critical graphs are exactly the graphs with an odd-ear decomposition
starting from an odd cycle.  In the general theorem ears may be open paths or closed odd cycles.
Two semantic points are essential in the triangle-free order11 setting:

1. initial cycles and closed ears have length at least5, since length3 would create a triangle;
2. open ears of length1 are chords and can be postponed until all vertices have been added.

Consequently every triangle-free factor-critical order11 graph is a chord supergraph of a
vertex-expanding odd-ear skeleton.  Chord ears interspersed in a decomposition can be moved after
all vertex-expanding ears without affecting later endpoints, so skeleton/chord separation is sound.

## Independent exact-iso enumeration result

`gen_fc_ears_closed.cpp` implements this without nauty/canonicalization:

- initial triangle-free odd cycles lengths5,7,9,11;
- open odd ears length≥3 and closed odd ears length≥5;
- maximum degree≤5;
- exact graph isomorphism deduplication only;
- then exhaustive triangle-free/maxdeg5 chord closure.

Census results:

```text
vertex-expanding skeleton counts:
  order5:   1
  order7:   3
  order9:  23
  order11: 348

chord additions considered: 12,447,956
local deduplicated rows:       137,672
final exact-iso dedup:          17,828
```

Comparison against the independently generated triangle-free exactcritical census:

```text
generated exact-iso rows: 17,828
triangle-free census:     17,828
exact-iso hits:           17,828
missing:                       0
```

A first version allowing only open ears produced17,809 and missed exactly19 types.  All19 missing
types have one articulation point.  This is an important semantic check: closed odd ears are not
optional in the general factor-critical ear decomposition.  After allowing triangle-free closed
ears of length≥5, reproduction is exact.

## Recursive small-factor consequence of Stehlík

The same color-class-size argument applies to smaller indecomposable critical join factors.  If
`G` is exact`k`-critical and its complement `H` is connected, then every `(k−1)`-coloring class in
a suitable coloring of `G−v` has size at least2.  Equality/parity gives:

```text
order5 exact3:   H−v has 2+2 cover                  ⇒ H factor-critical
order7 exact4:   H−v has 2+2+2 cover                ⇒ H factor-critical
order9 exact5:   H−v has 2+2+2+2 cover              ⇒ H factor-critical
order11 exact6:  H−v has 2+2+2+2+2 cover            ⇒ H factor-critical
order8 exact4:   H−v has 3+2+2 cover                ⇒ one triangle + perfect matching
order10 exact5:  H−v has 3+2+2+2 cover              ⇒ one triangle + perfect matching
```

Independent brute-force checks on the local catalogs strengthen the positive-row observation:

```text
order9 connected exactcritical complements:
  124/124 rows connected in local catalog
  1,116/1,116 vertex-deleted graphs have perfect matchings

order10 connected exactcritical complements:
  2,707/2,707 rows connected in local catalog
  27,070/27,070 vertex-deleted graphs have triangle+perfect-matching covers
  0/27,070 have pure perfect matchings
```

Thus general graph-coloring witnesses in small factors can be replaced by matching or
triangle+matching clique-cover witnesses.  The order9 branch enters the same odd-ear framework as
order11; order10 becomes a distinct “every deletion has triangle+perfect matching” structural
classification problem.

## Edge-count correction and Mathlib checkpoint

Do not describe edge counts11–26 as merely geometric.  They are the distribution of the abstract
connected exactcritical complement census itself; for example `C11` is triangle-free
factor-critical and hence an exactcritical complement.  The geometric positive rows are much more
concentrated, but row-level and unlabeled-type counts must be kept separate.

A useful formalization checkpoint is `FactorCriticalInterface.lean`.  Current Mathlib already
contains `SimpleGraph.tutte` and the perfect-matching API; the interface file compiles cleanly and
defines:

```lean
def IsFactorCritical (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ M : ((⊤ : G.Subgraph).deleteVerts {v}).coe.Subgraph, M.IsPerfectMatching
```

Thus one major piece of matching machinery is already kernelized.  Missing are the finite
critical-cover argument excluding Tutte violators and the odd-ear decomposition theorem itself.

## Kernel-checkability consequence

This is a major structural improvement, but not yet a complete kernel solution:

- the skeleton catalog is only348 types;
- chord closure still considers12.45m additions in the naive exact-iso prototype;
- formalizing Lovász ear decomposition and the Stehlík critical-graph theorem is nontrivial
  mathematical proof work, not just computation.

Thus the correct conclusion is narrower but strong: connected order11 no longer needs a
triangleful/triangle-free split or a hypergraph-state census as its conceptual foundation.  Its
central object is a factor-critical graph with a small odd-ear skeleton catalog.  The remaining
kernel bottleneck is chord-closure completeness plus formal proof of the two cited structural
theorems.
