# Uniform triple frontier after `H3.R1`

## Exact frontier

The reduction file

```text
reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.lean
```

splits the pure-uniform residual into:

- `H1`: `r=3`, `19≤n`;
- `H2`: `4≤r` with congruence/density cutoffs.

This is much sharper than the raw dense large-block leaf. The `r=3` leaf is explicitly the
`STS(19)` frontier in the file comments.

## STS reaches this exact leaf

For a full STS(n), with admissible `n≥19` and `K` its full triple family:

```text
|K| = n(n−1)/6
deg(v) = (n−1)/2
each triple meets 3(n−3)/2 other triples
```

Hence all nonnumerical `H1` hypotheses hold: uniformity, linearity, critical intersection degree,
and existence of three disjoint blocks. The cardinality and matching inequalities are easy for
`n≥19`.

The remaining numerical gates also hold:

```text
2n+2 ≤ n(n−1)/6
2n² ≤ 9(|K|−1)+3(n−3)floor((n−3)/2)
```

and the existential `(D,m)` gate is satisfied already at the extremal values

```text
m = (n−1)/2,   D = 3(n−3)/2.
```

Indeed, for odd n the first star inequality is exact:

```text
m(D+4) = m² + 3|K|.
```

Thus full STS(n) is not merely in the original dense leaf; it reaches the current deepest
`H3.R1.H1` residual.

## Structural meaning of the W9 numerical tuple

Let

```text
d_v      = number of blocks containing v
M        = |K|
D(T)     = Σ_{v∈T}(d_v−1)
z        = maximum vertex degree d_x
```

For a linear triple system, `D(T)` is exactly the number of other blocks intersecting `T`.
Criticality therefore gives `D(T)≥n` for every block `T`.

The W9 proof chooses:

1. a block `T` minimizing the degree-sum `S(T)=Σ_{v∈T}d_v`, and
2. a maximum-degree vertex `x` with `d_x=z`.

Writing `D=D(T)`, the always-valid structural inequalities are

```text
D+3 ≤ 3z
z(D+4) ≤ z² + 3M
```

and the extension stall inequality is

```text
2n² ≤ 9(M−1)+(n−3)D.
```

Thus the numerical tuple in `H1` is not arbitrary arithmetic: it is the shadow of a potential
stalled 0/1-move extension at a minimum-degree-sum block. However, the current reduction retains
only the numerical existential. It discards the actual partial coloring/blocking configuration.
A sharper reduction could carry that configuration forward.

## Exact slack identity

Define the star slack

```text
slack4 := z² + 3M − z(D+4) ≥ 0.
```

Let the petals of `x` be the non-center vertices occurring in blocks through `x`; linearity makes
them distinct. Then the counting proof behind W9 gives the exact identity

```text
slack4 =
  Σ_{B∋x} (S(B)−S(T))
  + Σ_{y outside x and its petals} d_y.
```

So slack4 decomposes into two nonnegative pieces:

- degree-sum irregularity of star blocks above the minimum;
- degree mass not covered by the maximum-degree star.

For a full STS, both pieces vanish:

```text
slack4 = 0.
```

Indeed every vertex is universal in the support and every star block has the same degree-sum.
This is a precise stability explanation for why complete regular STS examples are extremal for
the current one-move machinery.

If slack4 is zero, then:

1. every block through the maximum-degree vertex `x` has minimum degree-sum;
2. every positive-degree vertex other than `x` lies in a block with `x`.

If the support has all n vertices, the second condition forces `z=(n−1)/2`, hence n odd.
Even-order systems therefore cannot be exactly zero-slack universal-star systems, though the
slack lower bound may a priori be small.

## Consequences and suggested attack routes

1. **Do not spend effort mapping order8/9/10 finite certificates here.** They do not satisfy the
   exact interface and do not address the infinite uniform triple frontier.
2. **Quantify slack4.** A strengthened one-move theorem should use positive slack as a resource.
   Zero/near-zero slack is the rigid STS-like stability case; large slack should give recoloring
   or counting leverage.
3. **Enrich the residual.** Rather than reducing to the bare numerical existential, output the
   stalled coloring pattern: color classes meeting one/two/three vertices of `T`, unique blocker
   structure, and the maximum-star/minimum-degree-sum witnesses. That structure is present in the
   proof but erased by the current arithmetic residual.
4. **Split regularity/support strata.** Full STS is regular and complete. Irregular systems have
   positive star slack or uncovered degree mass; near-regular systems may be amenable to design
   stability methods.
5. **Congruence strata.** Complete universal-star zero slack requires odd support order. Even n
   and nonadmissible congruences may have exploitable forced slack, although this is not yet a
   proof.
6. **Literature boundary.** Kang–Kelly–Kühn–Methuku–Osthus proves EFL for sufficiently large n,
   but without an effective explicit threshold and not in Mathlib. The remaining exact middle is a
   genuine mathematical frontier, not a certificate-engineering artifact.

## Immediate formalization target

The cleanest next mathematical lemma is the slack identity above, expressed inside the existing
W9 development:

```text
z² + 3M − z(D+4)
  = star_degree_sum_excess + outside_star_degree_mass
```

It is elementary and kernel-friendly, and it exposes exactly what the current arithmetic proof
throws away. The harder step is a strengthened extension theorem parameterized by this slack.
