# Reverse-SDR bridge specification for low-m leaves

## Pure graph-theoretic sufficient theorem

Let `K` be a linear family of large blocks on `Fin 13`, with `m = |K| <= 11`, block sizes 3 or 4, and let `M` be its peeled 13-core. Let `E` be the size-2 edges of `M` not contained in any large block (the core pair graph).

Assume there is a proper edge coloring

```text
colE : E -> Fin 12
```

and an injective map

```text
c3 : K -> Fin 12
```

such that for every block `B` and every vertex `v in B`, no edge of `E` incident with `v` has color `c3 B`.

Then the MAF existential required by the low-m finite leaves holds with `k=12`:

```text
N c = { e in E | colE e = c }
```

for every `c : Fin 12`.

## Bridge obligations

- `N c` is a matching because `colE` is a proper edge coloring.
- `N (c3 B)` is disjoint from `B` because `c3 B` is absent at every vertex of `B`.
- Injectivity/properness of `c3` on intersecting large blocks follows because distinct large blocks intersect in at most one vertex and no single pair edge color can serve two blocks absent on overlapping vertex sets; in practice the theorem asks for injectivity directly.
- If `E` is the entire core pair graph, the residual inside the core is empty. Hence for `k=12` the degree bound is strict (`12+0<13`) and the equality-forest condition is vacuous.
- Noncore pair edges do not need to enter `N`. They are inserted afterward in reverse peeling order using the existing critical-core extension machinery: when a noncore edge is reinserted it has at most 12 already-colored line-graph neighbors, so one of the 13 final colors is available.

## Exact mathematical content remaining

Only the pure existence statement remains:

> Every relevant linear triple/quadruple family admits a proper 12-edge-coloring of its core pair graph with a system of distinct block common-absent colors.

The fixed-label version is equivalent after permuting color names: label the SDR color of block `B_i` by `i`; then color `i` is forbidden at every pair edge touching `B_i`.

## Computational evidence status

- m11/support12: all 211,446 canonical exact5 rows feasible (reported full scan).
- random m11 fixed-distinct k12: independently reproduced 100/100 here.
- fixed-distinct k11 also passes 500/500 random linear 11-triple systems not selected by exact5, supporting a universal small-n theorem.

## Structural clues

For triple-only support13/m11:

```text
d(v) = 12 - 2r(v)
l(uv) = 12 - r(u) - r(v)
deg_L(G)(uv) = d(u)+d(v)-2 = 2l(uv)-2
```

Thus the line graph is Eulerian and admits orientations with outdegree exactly `l(e)-1` at every edge-vertex. The hard part is kernel-perfect/Alon--Tarsi structure, not degree counting. Simple acyclic degeneracy fails experimentally.

For support12, the replication-zero vertex is universal in the core pair graph. Its star uses all 12 colors; deleting it gives a structured near-one-factorization problem on the 12 support vertices.
