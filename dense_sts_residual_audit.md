# STS hard-core audit for the dense large-block branch

## Exact interface correction

The raw dense leaf `Erdos19.erdos_19.R2.H2.R1.H2` and its critical high-degree child
`...R1.H2` are different interfaces.

- In the raw leaf, the large-block/square alternative is a negated conjunction, so triples never
  satisfy the positive `n<3*3` part. STS(n) enters for every admissible n with n<k, including n=9.
- In the high-degree critical child, there is an explicit positive minimum-rank premise `r*r<n`.
  For triple systems r=3 this means n>9. Thus the correct STS hard-core statement there is
  n=13,15,19,21,... rather than n≥9.

## STS passes the highcore critical-rank interface

Let K be the full block family of an STS(n), n>9 admissible. Then:

```text
r=3
r²=9<n
each vertex has replication (n−1)/2
k=K.card=n(n−1)/6
each block meets 3(n−3)/2 other blocks
3(n−3)/2 ≥ n for n≥9
```

Linearity and completeness are exact. Hence K satisfies the critical minimum-rank highcore
interface, including the high intersection-degree condition. It is not interval-orderable for
nontrivial STS, because interval triples in one linear order cannot cover all pairs exactly once.

## Position in the next reduction

The next reduction (`...H2.R1`) uses Fisher/packing and the first gap. For r=3,

```text
r²+r−1 = 11 ≤ n      for all n≥13
```

and the packing inequality also holds for admissible n≥13. Projective STS(13) is a pairwise
intersecting family and can be handled through the two-clique/split branch, but it is not the
generic STS case.

Generic STS examples with three pairwise disjoint blocks and no two-clique split go into the
hard `H1` residual of that level. Since STS is uniform, the subsequent spectral/group-packing
reduction routes it away from the strictly non-uniform branches and toward the pure uniform
branch `H3`.

## Pure uniform residual numerics for r=3

The uniform branch assumes approximately:

```text
15 = 2r²−r ≤ n
all block sizes exactly3
critical intersection degree
three pairwise disjoint blocks exist
2n+2 ≤ K.card
for every nonempty disjoint matching M, 2n+|M| ≤ K.card+1
```

For an STS(n), `K.card=n(n−1)/6`, so:

```text
2n+2 ≤ n(n−1)/6     already for n≥15
```

and the singleton-matching case gives the strongest simple consequence `K.card≥2n`, also true for
n≥15. Larger matchings only make the required inequality easier on the left but the quantification
is over all matchings; the displayed branch hypotheses are therefore consistent with STS.

The preceding uniform closure theorems cover only lower cardinalities (`2n+1`, `2n+|M|−2`, and a
limited peeling band). STS cardinality grows quadratically, so large STS naturally lie beyond those
mechanical closures and remain in the final uniform group-packing obstruction residual.

## Literature status

Kang, Kelly, Kühn, Methuku, and Osthus proved EFL for every sufficiently large n (Annals 2023),
so the dense STS core is not evidence that the mathematical theorem is false. However:

- the published theorem is asymptotic and does not supply an explicit effective n0;
- it is not currently a Mathlib theorem;
- using it in the prize proof would require an enormous formalization or an explicit externally
  justified black-box interface.

Stronger STS chromatic-index bounds around n/2 are still conjectural, but that is not needed for
EFL's weaker ≤n bound. The correct obstruction statement is therefore not “STS is unproved” but:

```text
the exact dense residual contains the uniform regular high-density core for which no short
elementary exact proof is currently available, while the known large-n theorem is ineffective
and unformalized.
```

## Consequence

Finite order8/9/10 lowclique certificates do not mechanically apply to this branch. If they become
relevant again, it will only be after a separate reduction extracts a finite small-order/critical-core
problem from the dense uniform residual. The immediate mathematical target should instead be the
exact final `H3` group-packing obstruction interface, not the raw dense parent alone.
