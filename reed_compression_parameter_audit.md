# Reed-compression parameter audit for rank-3 EFL

Let `H` be a linear 3-uniform hypergraph on `n` vertices and let `z=Δ(H)` be maximum vertex
replication.  For every triple `e`, its line-graph degree is

```text
deg_L(e)=Σ_{x∈e}(d_x−1) ≤ 3(z−1).
```

Hence the elementary greedy bound is

```text
q(H) ≤ 3z−2.
```

Therefore the trivially colorable low-degree regime is

```text
3z−2 ≤ n    ⇔    z ≤ (n+2)/3.
```

This is the exact meaning of the lower critical boundary: a counterexample must have positive
width `3z−n−3`.

## Clique compression

For a pairwise-intersecting family of triples, either it is a star of size at most `z`, or it is
non-star and has at most7 edges.  Thus

```text
ω(L(H)) ≤ max(z,7).
```

For `z≥7`, any epsilon-Reed-type theorem of the form

```text
χ(G) ≤ (1−ε)(Δ(G)+1)+εω(G)
```

gives asymptotically

```text
q(H)=χ(L(H)) ≲ (3(1−ε)+ε)z = (3−2ε)z.
```

Consequently the EFL target `q(H)≤n` is automatic in the regime

```text
z ≲ n/(3−2ε).
```

For the currently cited `ε≈0.119` quantitative theorem this threshold is approximately

```text
z ≲ 0.362n,
```

whereas elementary greedy/Brooks reaches only about `n/3≈0.333n`.  Full Reed (`ε=1/2`) would
give denominator2 and close the entire range `z≤(n−1)/2`, yielding the generalized-Vizing rank3
case.

Thus the remaining exact hard interval after epsilon-Reed compression is roughly

```text
0.362n ≲ z ≤ (n−1)/2.
```

This is a sharper parameterization than merely `z>n/3`: the hard core is not just non-greedy;
it is the genuinely high-replication interval.

## Interaction with universal stars

The upper endpoint `z=(n−1)/2` is exactly the universal-star/signed-transversal regime.  More
generally `u=(n−1)−2z` measures deviation from it.  In the compressed hard interval,

```text
z ≥ 0.362n   ⇒   u ≲ 0.276n,
```

so high-critical counterexamples are forced to be substantially star-like.  Positive `u` is no
longer just an arbitrary defect; it is bounded by the epsilon-Reed compression strength.

## Exactness caveats

1. The `0.119` epsilon theorem is asymptotic/quantitative graph-coloring machinery, not yet an
   effective finite Lean-ready theorem.
2. Additive lower-order terms matter for exact `q≤n`; the `0.362n` value is a first-order
   compression, not a proved exact threshold.
3. The line graph need not be quasi-line or claw-free, so quasi-line Reed theorems do not apply.
4. This parameter compression does not solve the high interval.  It does, however, show why
   universal-star/signed-transversal structure is unavoidable there.

## Consequence for proof design

A useful stratification is:

1. `z≤(n+2)/3`: elementary greedy coloring;
2. `(n+2)/3 < z ≲ 0.362n`: quantitative epsilon-Reed/local-density coloring, if made effective;
3. `z ≳ 0.362n`: necessarily star-like high-replication core; use universal-star petals,
   signed-transversal correlation, and critical terminal-shell structure.
