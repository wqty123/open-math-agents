# Universal-star signed-transversal interface audit

## Exact geometric reduction

For a linear 3-uniform hypergraph on `n` vertices, every vertex replication number `z` satisfies
`2z≤n−1`.  The clean universal-star case therefore requires the parity hypothesis

```text
n odd,   z=(n−1)/2.
```

If `x` has degree `z`, the `z` triples through `x` have pairwise disjoint petal pairs by
linearity.  These petal pairs contain `2z=n−1` distinct outside vertices, hence form a perfect
matching on `V\{x}`.

Every triple `T` not containing `x` then chooses at most one endpoint from each petal pair: if it
chose both endpoints of one petal, it would share that pair with the corresponding star triple,
contradicting linearity.  Since `|T|=3`, it actually chooses exactly one endpoint from each of
three distinct petals.  Thus the non-center subsystem is exactly a signed partial transversal
hypergraph, generalizing the finite core13 star model.

For even `n`, `z≤(n−2)/2`; there is at least one outside vertex not covered by maximum-star
petals.  The general parameter should therefore be

```text
u=(n−1)−2z
```

the number of outside vertices not covered by the maximum star.

## Coloring significance

Let `z=(n−1)/2` and `n=2z+1`.  The star edges require `z` distinct colors.  At first sight this
leaves `z+1` other colors for transversal triples, but the reduction is stronger: a transversal
triple touches only three petals, so it is disjoint from the star edges of the other `z−3`
petals and may reuse those star colors.  Hence each transversal triple has a potential palette of
size about

```text
(z+1)+(z−3)=2z−2=n−3.
```

This is close to the generalized-Vizing scale and explains both why the universal-star model is
structurally attractive and why it is not automatically easy: the hard list-coloring correlation
is exactly which star colors are forbidden by the three touched petals.

## Compatibility structure

As in core13, encode a transversal triple as a signed partial vector over petal coordinates.  Two
transversal triples share a vertex exactly when they are defined at a common coordinate with the
same sign.  Distinct agreement coordinates give distinct shared vertices.  Therefore linearity is
equivalent to

```text
same-sign agreement count ≤1
```

for every pair of triples.  The finite core13 prototype already validates the center-avoidance
and petal-transversality direction in Lean; the general theorem still needs to be formalized for
variable petal count `z`.

## Audit caveats

1. The reduction does not trivialize exact coloring.  The signed-transversal subsystem can still
   have maximum replication close to `z`, and its exact edge-coloring problem retains the
   generalized-Vizing difficulty.
2. Full STS is not known to be easy: the stronger Rosa-type bounds are conjectural, and exact
   `q≤v` for STS still appears to sit inside the same open exact frontier.
3. The interface is most useful as a structural decomposition: universal/near-universal stars
   give petal geometry, while positive slack `u=(n−1)−2z` measures deviation from that model.

## Group-divisible-design reformulation (added)

In the exact universal-star case `n=2z+1`, deleting the center `x` does more than produce signed
transversals.  If the ambient system is a Steiner triple system (every pair covered exactly once),
the non-center triples form a **3-GDD of type `2^z`**:

- the groups are the z star petals, each of size2;
- every block meets each group in at most one point;
- every pair from distinct groups is covered exactly once;
- pairs inside a group are precisely the star edges and are not covered by transversal blocks.

Thus the edge-coloring problem is literally the chromatic index of this GDD, with color classes
being partial parallel classes, plus the forced z distinct colors of the star edges.

Numerically the transversal subsystem has maximum vertex replication `z−1`, while there are only
`z+1` colors not used on the star.  If it could be colored with just those fresh colors, the full
STS would be `2z+1=n` colorable.  This shows the exact difficulty sharply: even the zero-slack STS
core would follow from a very strong `Δ+2`-type chromatic-index theorem for arbitrary 3-GDDs of
type `2^z`, or from a correlated use of the z star colors on unused petals.

This is a better literature interface than the informal signed-vector wording: search terms should
include `chromatic index of group divisible designs`, `partial parallel classes`, `frames`, and
`resolvable/nearly resolvable GDDs`.  Initial searches found definitions and STS configuration
results, but no general exact theorem for arbitrary type-`2^z` 3-GDDs.  This remains a promising
targeted literature audit rather than evidence of a shortcut.

### Resolvability numerics

The type-`2^z` transversal GDD has replication number `z−1` and block count

```text
2z(z−1)/3
```

when integrality conditions permit it.  Full parallel classes exist only if `3 | 2z`; hence the
minimum possible chromatic index is:

- `z−1` only in the fully resolvable/divisible case;
- otherwise at least `z`.

The fresh non-star palette has `z+1` colors, so the slack above the absolute minimum is only one
or two depending on divisibility.  This makes the full-STS core a near-resolvability problem for
3-GDDs of type `2^z`, not a loose edge-coloring problem.  It also explains why direct Reed-type
bounds are attractive: even the ideal Reed bound would give approximately `2z−2`, safely below
`2z+1`, but current exact graph-coloring theorems do not cover this class.

### Literature distinction: existence is not universality

Hanani/nearly Kirkman triple systems show that for many admissible orders there exist STS(v)
with chromatic index close to `(v+1)/2`.  This does **not** imply that every STS(v) has such a
coloring.  General arbitrary-STS bounds still go from the replication lower bound about `v/2` to
the Brooks bound about `3v/2`, with probabilistic asymptotics but no exact universal `≤v` theorem.
Thus the existential design literature cannot close the EFL full-STS core.
