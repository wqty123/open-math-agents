# Low-clique exceptional branch closure notes

## Triangle-free necessity (no unproved FC assumption)

For triangle-free H, every clique has size at most 2. If the complement G is exactly
6-vertex-critical on 11 vertices, then every H-x can be covered by 5 cliques. Since H-x
has 10 vertices, such a cover is necessarily a perfect matching. Hence factor-criticality
of H is a necessary consequence of exact criticality, not an extra assumption.

Conversely, if H is factor-critical and triangle-free, H itself cannot be covered by five
cliques of size at most 2 (they cover at most 10 of the 11 vertices), so chi(G)>=6.
Deleting any x gives a perfect matching of H-x, hence a 5-coloring of G-x; adding x as a
singleton also gives a 6-coloring of G. Therefore exact 6-vertex-criticality of G is
equivalent to factor-criticality of its triangle-free complement.

Using the natural degree consequences deg_G(v)>=5 (so maxdeg_H<=5) and factor-critical
mindeg_H>=2, the full edge range is 11..27. The canonical connected triangle-free
superset has 31,514 graphs, of which 17,828 are factor-critical. Exact support/capacity
clique-cover filtering leaves 110 positive types / 208 valid covers, exactly the 110
distinct support-valid catalog triangle-free complement types, with no extras.

## Triangle-containing connected branches (computational exact hits; FC-pruned prototype)

Under the temporary factor-critical pruning prototype:

- exactly-one-triangle: 136,096 candidates -> 100,311 FC -> 8,391 survive the
  one-triangle+matching 5-cover obstruction -> 24 positive support-valid types.
  These exactly match all 24 support-valid connected one-triangle catalog rows.
- exactly-two-triangles: 3,766 survive general 5-cover obstruction -> 3 positive types,
  exactly matching all 3 support-valid connected two-triangle catalog rows.
- exactly-three-triangles: 1,070 survive -> 1 positive type, exactly matching the
  support-valid connected three-triangle catalog row.

This is exact evidence but not yet a completeness proof because the first filter used FC
as a pruning device. The unrestricted direct criticality/geometric filter is being run
separately.

## Disconnected complements and order-10 reduction

Every support-valid disconnected d11 catalog row has complement H11 = H10 + isolated
vertex. Thus G is a join of a dominating vertex with G0 on 10 vertices, and exact
6-criticality of G is equivalent to exact 5-criticality of G0.

For H10 = complement(G0), exact 5-criticality was tested directly by clique covers:
cover5(H10) yes, cover4(H10) no, and cover4(H10-x) yes for every x. Enumerating all
connected order-10 maxdeg<=5 candidates with 9..25 edges gave:

  candidates: 1,156,842
  cover5:     1,137,410
  no cover4:    384,069
  exact critical: 2,707

Adding an isolated vertex and applying support/capacity exact-cover filtering gives
exactly 6 positive types / 7 valid covers. These exactly match all six support-valid
disconnected d11 catalog rows, with no extras.

Caveat: full disconnected completeness must also rule out other join factorizations
(4+2, 3+3, etc.), not only the 5+1 case realized in the catalog.
