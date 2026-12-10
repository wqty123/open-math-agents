# Critical-graph and density notes for the uniform rank-3 frontier

## 1. Status of generalized Vizing literature

The exact generalized-Vizing target is Berge–Füredi:

```text
q(H) ≤ Δ([H]_2)+1
```

for loopless linear hypergraphs.  It is still open in general and would imply EFL because
`Δ([H]_2)≤n−1`.

The 2025 Bretto–Faisant–Hennecart paper proves only conditional cases:

```text
Theorem 1: ar(H) ≥ sqrt(Δ([H]_2)+1)       ⇒ q(H)≤Δ([H]_2)+1
Theorem 2: k-uniform (k+1)-regular linear ⇒ q(H)≤Δ([H]_2)+1
Corollary 3: Δ(H) ≤ sqrt(Δ([H]_2)+1)+1     ⇒ q(H)≤Δ([H]_2)+1
```

For dense 3-uniform critical residual instances, `ar=3`, `Δ(H)=Θ(n)`, and
`Δ([H]_2)=2Δ(H)=Θ(n)`.  None of these hypotheses apply.  Thus this literature does not close or
materially reduce the frontier.  Its proof is nevertheless useful methodologically: it passes to
critical hypergraphs and uses Brooks' theorem in the regular extremal case.

## 2. Density–variance split check

R1's variance derivation is correct for a critical 3-uniform residual.  Criticality gives, for
every triple `e`,

```text
d_L(e)=Σ_{v∈e}(d_v−1) ≥ n,
```

hence `Σ_{v∈e} d_v ≥ n+3`.  Summing over all `M` triples gives

```text
Σ_v d_v² ≥ M(n+3).
```

With `μ=3M/n`,

```text
Var(d) = (1/n)Σ_v d_v²−μ²
       ≥ M(1+3/n) − 9M²/n².
```

So asymptotically, when `M<n²/9`, positive degree variance is unavoidable.  Around the current
low arithmetic-density edge `M≈0.0958n²`, the forced variance scale is about `0.013n²`, so the
standard deviation scale is about `0.11n`.  This is a genuine structural resource, not noise.

Caveat: criticality only forces each individual triple to contain a vertex of degree at least
roughly `(n+3)/3`; it does **not** by itself show that low-degree vertices are petals of high
centers.  That petal/fan interpretation needs additional linearity/coloring arguments.

## 3. Gallai low-degree subgraph: a potentially stronger critical-graph resource

Let `G=L(H)` be the line graph and suppose it is `(n+1)`-critical.  Every vertex of `G`
corresponds to a hyperedge `e` and has degree `d_L(e)≥n`.  Call hyperedges with exact degree `n`
low-degree vertices of `G`.

Gallai's theorem says the subgraph induced by these degree-`n` vertices is a **Gallai tree**:
every block is a complete graph or an odd cycle.

This is unusually restrictive in a linear triple-system line graph:

- a clique block is a pairwise-intersecting family of triples;
- in a linear 3-uniform hypergraph, such a family is either a star or a bounded nonstar
  intersecting configuration (at most Fano-plane type size7);
- an odd-cycle block is a cyclic chain of triple intersections.

Thus the low-density regime may be attacked by combining:

```text
critical edge-degree equations
+ forced degree variance
+ Gallai-tree structure of exact-degree-n hyperedges
+ star/triangle/cycle geometry in linear triple systems.
```

This is more specific to finite/exact EFL than the asymptotic nibble route and is not currently
captured by the bare `(D,m)` arithmetic interface.

## 4. Complete-coloring/palette interface caveat

If two color classes of an `n`-coloring can be merged, then `K.erase T` is `(n−1)`-colorable and
`T` can use the unused color.  Hence a hard coloring must be complete/non-mergeable.  Equivalently,
for every color pair `(α,β)` there is a vertex incident with both colors.

However, completeness alone is likely weak for full STS-like instances: palettes of size about
`(n−1)/2` have enough pair capacity to cover `K_n` many times over.  It becomes strong only when
combined with matching/color-class intersection structure and the low-density variance constraints.
