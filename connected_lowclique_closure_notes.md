# Connected low-clique order-11 closure prototype

This is an unrestricted connected-branch enumeration, not the earlier factor-critical-pruned
triangle prototype.

## Generation scope

Input candidates are all canonical connected order-11 graphs H with maximum degree at most 5
and 9..27 edges. The degree bound is structural: H is the complement of the block-intersection
graph G, and a 6-critical G has minimum degree at least 5, so deg_H(v)=10-deg_G(v)<=5.
Connectedness is the branch being treated. The edge range adds no extra restriction: connectedness
gives e>=10 (9 is only a harmless conservative lower bound), while maxdeg<=5 gives e<=27.

Generated with canonical nauty/geng labeling:

  connected maxdeg<=5 order-11 candidates: 21,503,340

## Exact-criticality filter

For H=complement(G), independent sets of G are cliques of H. Exact 6-vertex-criticality of G
is tested directly and equivalently by clique covers:

  cover6(H) yes
  cover5(H) no
  cover5(H-x) yes for every vertex x

The optimized bitset/memoized filter leaves:

  exact-critical abstract types: 31,477

This makes no factor-critical assumption and no triangle-count restriction. The implementation
uses an exhaustive clique-partition recursion with memoization; singletons make at-most/exact
cover equivalent in the usual way.

## Geometric exact-cover filter

Each exact-critical H is then tested for a support-valid dual exact clique cover of G:
clique sizes 2..5, exact cover of intersection edges, label incidence capacity at most 3,
and total excess 20 or 21 (equivalently terminal support 13 or 12 after private padding).

Result:

  positive geometric types: 138

Comparison with the extracted d11 exact-critical catalog:

  connected support-valid catalog rows: 143
  distinct canonical complement types: 138
  hits: 143/143 rows, 138/138 distinct types
  extra positive types: 0

Thus the unrestricted connected-branch computational pipeline exactly reproduces every
catalog type and introduces no false positive types. It does not yet constitute a kernel
completeness proof: the remaining hard object is certification of the canonical graph
generation/enumeration itself.

Files:

- fast_crit_filter.cpp
- fast_geo_filter.cpp
- g11_connected_exactcrit.graph6 (31,477 lines)
- g11_connected_realizable.graph6 (138 lines)
