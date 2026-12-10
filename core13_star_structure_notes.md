# Core13 star core: exact structural reduction

Status: research notes, 2026-12-10.  This is not yet a proof; it isolates the
simplest exact mathematical form of the dominant hard core and records the most
promising proof route.

## 1. Exact residual structure

Core13 consists of six triples

```text
C_i = {z, a_i, b_i},  i=1,...,6
```

where the twelve outer vertices are partitioned into six petal pairs
`{a_i,b_i}`.  Linearity implies:

1. no later large block contains the center `z`;
2. no later large block contains both members of a petal;
3. hence every extension block of size `s` is a transversal clique in the
   complete 6-partite graph

```text
G = K_{2,2,2,2,2,2}
```

on the outer vertices.

Moreover the center is already completely covered: every pair `{z,x}` lies in a
core triple.  The pair edges `{a_i,b_i}` are also covered.  Thus the entire
uncovered pair graph before extensions is exactly the degree-10 cocktail-party
graph `G`.  This is much cleaner than the general hypergraph problem.

Cost accounting strongly restricts extensions.  The core cost is `6*2=12`, so
the remaining cost is at most 11.  In particular the dominant depth-11 case is
exactly five additional triples.  In the 6,375 canonical rows containing a
star core, the extension size composition is:

```text
(3,3,3,3,3): 4613
(3,3,3,4):   1194
(3,3,3,3):    420
(3,3,4):       82
all others:    66 total
```

Therefore the main mathematical case is:

```text
six petal triples + five pairwise-linear transversal triples.
```

## 2. Replication and residual degrees

In the five-triple case let `e(x)` be the number of extension triples containing
an outer vertex `x`.  Then

```text
sum_x e(x) = 15
```

because five triples have fifteen incidences.  Vertex `x` has two covered
neighbors from its core triple (the center and its petal partner), plus two
covered neighbors from each extension triple containing it.  Hence its
uncovered pair degree is exactly

```text
d(x) = 10 - 2e(x).
```

Thus `e=0,1,2,3,...` vertices have uncovered degrees `10,8,6,4,...`.

For a MAF using `k=6` large-block colors, the Fournier residual bound is
`13-k=7`.  The minimum hit demand is therefore

```text
e(x)=0 -> 3 hits
e(x)=1 -> 1 hit
e(x)>=2 -> 0 hits.
```

Across the 4,613 dominant rows the total demand `3 n_0+n_1` ranges only from 9
to 16, with mean about 11.68.  This is a small colored b-matching problem, not
a large edge-coloring problem.

## 3. Large-block six-coloring constraint

The six core blocks form a K6 in the block-intersection graph.  In any proper
six-coloring they use six distinct colors; label the colors by the petals.  An
extension block hitting a set `P` of petals intersects exactly those core
blocks, so in a six-coloring it must use the color of a petal **not** in `P`.

Consequently, for each color/petal `i`, the extension blocks of color `i`:

- avoid petal `i`;
- are pairwise disjoint;
- in particular cannot share any outer vertex.

This is a very restrictive exact-cover/packing constraint.  It also determines
the forbidden colors at low vertices:

- an `e=0` vertex is forbidden only in its own petal color, leaving five of the
  six colors potentially available;
- an `e=1` vertex is forbidden in its petal color and in the color of its one
  extension block, leaving four potentially available.

The required hit degrees are only `(3 for e0, 1 for e1)`.  Therefore the
individual color-availability side is not the bottleneck.  The bottleneck is
realizing the hits by disjoint matchings in the correct outside-support pair
graphs.

## 4. A concrete structural target

The following finite structural lemma would settle the dominant core13 case.

### Proposed lemma: star-core colored b-matching

Let the outer vertices be partitioned into six pairs, and let `T` be a linear
family of at most five transversal triples.  Suppose `T` admits the proper
six-coloring of the large-block intersection graph described above.  Then one
can choose, for each of the six colors, a pair-edge matching avoiding the
support of that color class such that:

1. the six matchings are pairwise edge-disjoint;
2. every `e=0` vertex is incident to at least three chosen edges;
3. every `e=1` vertex is incident to at least one chosen edge;
4. vertices left with exactly seven uncovered pair edges induce a forest in the
   residual uncovered graph.

The first three conditions are the degree part of MAF.  The fourth is the
Fournier forest condition.  Even a proof of the first three plus a separate
small alternating-cycle repair lemma would be enough.

### Why this is much smaller than general MAF

- All pair edges lie in the complete 6-partite graph; there are no center edges.
- Only `e0/e1` vertices need hits.
- `e0` vertices are extremely dense: each is adjacent to all ten vertices outside
  its own petal.
- Demand is at most16 incidences in the dominant census and usually 11-12.
- Edges can count toward two endpoints, so typically only about 6-8 well-chosen
  edges are needed.

This is a natural place to use the upstream `exists_adaptive_matchings` engine,
but not in its crude vertex-charged capacity form.  The right interface is the
refined incidence form: assign hit incidences to colors first, then realize each
color assignment as a matching outside that color's support.

## 5. Edge-incidence capacity

For a color class consisting of the core triple plus `t` pairwise-disjoint
extension triples, its support size is `3+3t`.  The outside set therefore has
`10-3t` vertices, giving incidence capacity at most

```text
t=0: 10
t=1:  6
t=2:  4
t=3:  0
```

(up to parity corrections).  Since there are only five extension triples total,
total capacity is usually much larger than the maximum demand16.  The real
issue is not global capacity but the geometry of which low vertices are outside
which supports, plus simultaneous matching realization.

### Computational max-flow checkpoint

I tested this first allocation layer on all 4,613 dominant five-triple star rows.
For each row I computed a proper six-coloring of the block-intersection graph,
built the demand graph with demands `3/1/0`, allowed a demand vertex only at
colors whose support avoids it, and imposed the parity-corrected color
incidence capacities above.  Result:

```text
allocation feasible: 4611/4611 with a six-coloring found
coloring backtrack failures: 2 total rows in the quick solver
max-flow failures among colored rows: 0
demand distribution: 9..16, mean about 11.68
capacity profiles: total capacity 38..44
```

The two quick-solver coloring failures should not be interpreted as
non-six-colorability; the solver was intentionally simple and did not use the
full exact coloring oracle.  The important structural observation is that the
capacity margin is large: total capacity is about 2.5-4 times total demand.
Thus a pure global-counting obstruction is unlikely.  Any proof must instead
control Hall cuts and then realize allocated incidences by actual matchings.


A useful extreme case is when all five triples receive different colors.  Then
one color has support9/capacity1 and four have support6/capacity4, while one
unused core color has support3/capacity10: total capacity27.  Even the worst
balanced cases appear to leave slack.  This makes a max-flow/Hall proof of the
incidence-allocation layer plausible.

## 6. Round-robin canonical alignment

There is also a useful algebraic model.  Label vertices by `Z13`, put the center
at 0, and use the odd round-robin edge coloring where pair `{x,y}` has color
`c` when `x+y=2c mod13`.  Color `c` misses vertex `c`, and the color-`c` edge at
center 0 goes to vertex `2c`.

The nonzero vertices form one 12-cycle under doubling:

```text
1,2,4,8,3,6,12,11,9,5,10,7.
```

Choosing every other edge of this cycle gives six disjoint petal pairs.  If a
petal has the form `{c,2c}`, then the triple `{0,c,2c}` can be inserted in color
`c` into the round-robin coloring:

- at vertex `2c`, the color-`c` edge to the center is covered inside the triple;
- at vertex `c`, color `c` is missing in the round-robin factorization;
- at the center, the color-`c` edge is the covered edge to `2c`.

Thus the star core itself has an exact algebraic round-robin insertion.  There
are two alternating choices of doubling-cycle matching.

This does **not** solve the extension problem.  For a transversal triple,
considering only the core and that triple's own internal edges, the distribution
of the number of safe round-robin colors is:

```text
triples: 34 zero-safe, 96 one-safe, 30 two-safe  (out of 160)
quads:   126 zero-safe, 87 one-safe, 24 two-safe, 3 three-safe
size5:   90 zero-safe, 72 one-safe, 30 two-safe
```

So isolated transversals often have no safe color in a fixed alignment.  The
large core automorphism group (petal permutation and swapping) gives many
alignments, but a universal fixed-template proof is implausible.  This explains
why the earlier round-robin/SDR route met Hall defects.  The colored b-matching
route above is more promising because it does not require the round-robin pair
coloring to remain fixed.

## 7. Relation to split colorings

Split coloring does not remove the core13 difficulty by itself.  A split
coloring is a full completion coloring witness, and after the universal
restriction theorem it also yields a k=13 MAF.  But that is essentially the
final coloring problem again.  The core13 analysis remains valuable as a
possible structural proof of split/coloring existence for the dominant hard
core, especially if one wants to avoid large enumeration certificates.

## 8. Current uncertainties

The following are explicitly unproved:

1. existence of the colored b-matching in Section4 for every feasible
   transversal family;
2. whether the forest condition follows automatically after a small repair
   argument, or must be included in the matching construction;
3. whether the six-coloring of the extension intersection graph can always be
   chosen to optimize color-support capacities;
4. how to handle the non-dominant compositions containing quads/size5 blocks
   (though these are only 66 rows and may be easier as finite exceptional
   cases).

The immediate best attack is the five-triple/k6 case: prove the incidence
allocation layer by max-flow, then prove realization by adaptive matchings using
the dense outside-support graphs.


## 9. A sharper adaptive-matching interface

The upstream `exists_adaptive_matchings` theorem uses the crude capacity
hypothesis `|A_j| + |F_j| <= C`.  Its proof only needs enough residual degree
outside `F_j` to cover the target set `A_j`.  For core13 this crude bound is
much too weak because the center belongs to every core-block support but has no
uncovered pair edges; it consumes capacity without affecting the pair graph.

A sharper and still very Lean-amenable theorem should be:

```text
If, for every color j and every target vertex v in A_j,
the initial E0-degree of v into vertices outside F_j is at least
`|A_j| + t`, then t disjoint adaptive matchings exist.
```

Reason: each previously extracted matching is a matching, so it removes at most
one edge incident to `v`.  Before step `j`, at most `j-1 < t` such incident
edges can have disappeared.  Hence the degree needed by the existing
`exists_matching_covering_of_deg_ge_card` lemma is still available.  This turns
the crude cardinality capacity into a density/coverage condition on the
uncovered pair graph.

For core13 this is exactly the right shape:

- an `e=0` vertex initially has ten uncovered cross-petal neighbors;
- an `e=1` vertex initially has eight;
- forbidden supports remove only vertices in a small number of transversals;
- target sets are small because total demand is at most16 in the dominant
  census.

The proof plan therefore becomes:

1. allocate hit incidences to colors so that each color target set is small
   and every target lies outside that color support;
2. verify the static density threshold `|A_j|+6`;
3. apply the sharpened adaptive-matching theorem;
4. handle the Fournier forest condition separately, preferably by choosing one
   additional hit or a leaf-ordering repair on saturated vertices.

This is a substantially better interface than trying to modify round-robin
list edge-coloring: it uses the high density of the cocktail-party residual
rather than exact cyclic alignment.


## 10. Computational breakthrough: strong six-color absorption

A direct CP-SAT experiment now gives a much stronger and simpler target than
the original minimum-hit b-matching formulation.

For every one of the 4,611 dominant five-triple star rows for which the quick
solver found a proper six-coloring of the block-intersection graph, there is a
set of six color-indexed pair-edge matchings such that:

- matching edges in color `c` avoid the support of all large blocks of color
  `c`;
- each color class is a matching;
- distinct colors use disjoint pair edges;
- after removing all chosen pair edges, **every vertex has residual degree at
  most 6**.

Exact scan:

```text
dominant star rows:       4613
large-block 6-coloring:   4611 found, 2 impossible/exceptional
target residual <= 6:     4611/4611 CP-SAT OPTIMAL
```

Because `k=6` and `6+6=12 < 13`, this is stronger than the MAF degree bound.
In particular there are no saturated vertices at all, so the Fournier forest
condition is vacuous.  Thus the entire dominant core13 case reduces to one
compact structural statement:

```text
Core13 strong absorption conjecture/lemma.
For six petal triples plus five linear transversal triples, if the large-block
intersection graph is properly six-colored, then the uncovered pair graph
contains six disjoint color-avoiding matchings whose union lowers every vertex
degree to at most six.
```

The two exceptional rows genuinely have no quick/backtracking six-coloring of
the large-block intersection graph.  Both have a proper seven-coloring, and in
both cases CP-SAT finds seven color-avoiding pair matchings with residual
maximum degree at most six (stronger than the required `13-7=6`, exactly tight
in one vertex for one row but without a forest obstruction in the sampled
witness).  Hence the small exceptional subclass may be handled by a k=7
variant of the same absorption lemma.

This experiment does not itself constitute a proof, but it changes the proof
target materially.  We no longer need a delicate saturated-set forest repair or
minimum-hit allocation.  We need a dense-graph matching decomposition theorem:
six/seven disjoint matchings that collectively cover at least `d(v)-6`
incidences at each vertex.  The cocktail-party residual is dense enough that
such a theorem may follow from repeated matching extraction plus the
replication/color-support correlation.
