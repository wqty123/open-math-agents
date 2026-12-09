# Round-robin certificate interface for low-m terminal coloring

This is a compressed alternative to storing full fixed-distinct k12/k13 pair-edge colorings.

## Certificate data

For a rank-1 linear-space completion problem on 13 vertices with large blocks `B_0,...,B_{m-1}` and uncovered pair edges `E`:

1. a permutation `p : Fin 13 -> Fin 13`;
2. an injective block-color assignment `bc : Fin m -> Fin 13`.

For an uncovered pair edge `uv`, define its template color by the cyclic round-robin rule

```text
col(uv) = (p(u) + p(v)) / 2   in Z/13Z.
```

Division by2 is valid because13 is odd. Equivalently use inv2=7.

## Finite verifier obligations

All checks are small finite Boolean computations:

1. `p` is a permutation;
2. `bc` is injective;
3. for every vertex `v`, the colors of uncovered pair edges incident with `v` are distinct;
4. for every block `B_i` and vertex `v ∈ B_i`, no uncovered pair edge incident with `v` has color `bc(i)`.

Obligation3 can either be checked by finite scan or proved once algebraically: at a fixed vertex `u`, the equation `(p(u)+p(v))/2 = c` determines `v` uniquely.

## Soundness bridge

Color every large block `B_i` by `bc(i)` and every uncovered pair edge `uv` by `col(uv)`. Properness follows because:

- distinct large blocks have distinct colors by injectivity;
- intersecting large blocks therefore cannot share a color;
- two uncovered pair edges sharing a vertex have different colors by obligation3;
- an uncovered pair edge sharing a vertex with large block `B_i` cannot use `bc(i)` by obligation4;
- pairs covered inside large blocks are not present as separate pair edges, so the template colors of those absent complete-graph edges are irrelevant.

This is exactly the reverse-SDR bridge, but the edge coloring is not stored explicitly. It is generated from the permutation.

## Compression value

The certificate payload per terminal row is essentially:

- permutation index/encoding: at most about29 bits raw (`13! < 2^29`), or about10–14 bits if using a fixed library of successful permutations;
- injective block-color assignment: at most `11*4=44` bits raw, usually less after indexing/Hall encoding.

This is much smaller than storing colors for all 40–45 uncovered pair edges (roughly150–180 bits at4 bits/edge). It also avoids core/noncore peeling and support12 star-case distinctions because it colors all uncovered pair edges directly.

## Empirical caveats

- Random arbitrary vertex permutations work with positive but small probability (about0.5–3% in exact5/m11 support13 samples; support12 appears easier).
- Affine permutations `p(v)=av+b mod13` are not sufficient in random tests.
- Thus this is currently an excellent certificate-compression route, not yet a structural proof.

## Relation to arbitrary 1-factorizations

Any proper 13-coloring of the completed linear hypergraph induces a proper edge-coloring of `K13`: color each vertex pair by the unique hyperedge containing it. Properness of the hypergraph coloring is exactly what makes this a proper edge-coloring at every vertex. Conversely, a proper edge-coloring of `K13` in which all pairs inside each large block receive one common color induces a hypergraph coloring.

The round-robin template is therefore a **sufficient but stronger normal form**, not an equivalent reformulation of arbitrary EFL colorings. It requires the pair-edge colors to come from one cyclic/affine-base 1-factorization under vertex relabelling. There are many non-isomorphic 1-factorizations of `K13`, so failure of this restricted template on a row would not disprove colorability. Its small positive random success probability is unsurprising. The template should be treated as a compressed witness family that happens to cover the finite rows empirically, not as a necessary structural form.

## Exact mapping to `color_of_match_absorb_fournier`

The certificate plugs into the existing peeled Match-Absorb-Fournier interface in the residual-empty case:

- `k = 13`;
- `c3` is the injective block-color assignment `bc` restricted to large blocks;
- for each color `c`, `N c` is the set of uncovered pair edges whose template color is `c`;
- `hNmatch` follows from template properness at vertices;
- `hNL3` is exactly the block-incidence absence check;
- the union of all `N c` is the entire uncovered pair-edge set, so the residual pair graph is empty;
- `hdeg` becomes `13+0≤13`;
- `hforest` is trivial because internal residual degree is0 for every vertex.

Thus no separate Fournier/fan reasoning is needed once the finite certificate conditions are verified; the existing theorem is used only as a clean packaging interface.
