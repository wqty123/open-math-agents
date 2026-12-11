# q=3 tight leaf-allocation lemma

## Statement

Let `U=B∪L` be the ten non-`A` vertices, partitioned into mandatory `B` vertices and optional low vertices.  Let `A={a1,a2,a3}` with capacities `3,3,3`.  Assume:

1. each `a_i` is nonadjacent in the pair graph to at most two vertices of `U`;
2. every `b∈B` is adjacent to at least one `a_i`;
3. for every pair `i≠j`, at most one `b∈B` is nonadjacent to both `a_i` and `a_j`;
4. at most one low vertex is nonadjacent to all three `A` vertices.

Then there is an assignment of distinct vertices of `U` to the nine `A`-ports such that:

- each `a_i` receives exactly three adjacent vertices;
- every `b∈B` is assigned;
- exactly one low vertex is left unassigned.

## Dummy-perfect-matching proof

Create a bipartite graph `X+U` as follows.

- For each `a_i`, put three clones `a_i^1,a_i^2,a_i^3` on the left.  Each clone has the same neighbors in `U` as `a_i`.
- Add one dummy left vertex `d` adjacent to every low vertex in `L`.

The left side has size 10 and the right side `U` has size 10.  We verify Hall's condition.

Let `S` be a set of left vertices, write `z` for the number of non-dummy clones in `S`, and let `Z` be the set of underlying `A` vertices represented by those clones.

For the non-dummy neighborhood `N_0(S)`:

- if `|Z|=1`, then `|N_0(S)|≥8`, because one `A` misses at most two of the ten vertices of `U`;
- if `|Z|=2`, then `|N_0(S)|≥6`, because the union of the two missing sets has size at most four;
- if `|Z|=3`, then `|N_0(S)|≥9`, because every `B` is adjacent to some `A`, so only a low vertex can be nonadjacent to all three, and hypothesis (4) bounds the number of such low vertices by one.

If the dummy `d∉S`, then `z≤3|Z|`, and the three displayed bounds immediately give `|N(S)|=|N_0(S)|≥z`.

Now suppose `d∈S`.  If `|N_0(S)|≥z+1`, there is nothing to prove.  Otherwise the displayed bounds force one of two tight cases:

1. `|Z|=2`, `z=6`, and `|N_0(S)|=6`.
   Then all four vertices outside `N_0(S)` are nonadjacent to both underlying `A` vertices.  By hypothesis (3), at most one of those four vertices is mandatory `B`; hence at least three are low.  The dummy is adjacent to all low vertices, so it enlarges the neighborhood. Thus `|N(S)|≥7=z+1`.

2. `|Z|=3`, `z=9`, and `|N_0(S)|=9`.
   The unique vertex outside `N_0(S)` is nonadjacent to all three `A` vertices.  By hypothesis (2) it cannot be mandatory `B`, so it is low.  Again the dummy enlarges the neighborhood, giving `|N(S)|=10=z+1`.

Hence Hall's condition holds in all cases, and the auxiliary bipartite graph has a perfect matching.

In this matching, every right vertex of `U` is matched.  The dummy is matched to exactly one low vertex, which we declare unused.  All other right vertices are matched to `A`-clones.  Collapsing the clones gives exactly three distinct adjacent leaves at each `a_i`; every mandatory `B` is used because the dummy is not adjacent to `B`. ∎

## Why the geometric hypotheses hold in the no-bad-`B` case

For depth-11 pure-triple rows:

- Hypothesis (1) is immediate: a rep1 vertex lies in only one triple, hence has only its two triple mates as nonneighbors; if one mate is another `A`, the number of nonneighbors inside `U` is even smaller.
- Hypothesis (3) also holds: `b` is nonadjacent to `a_i` exactly when it lies in the unique triple `T_i` containing `a_i`.  A `B` nonadjacent to both `a_i,a_j` lies in `T_i∩T_j`.  Distinct triples meet in at most one vertex; if `T_i=T_j`, that triple contains `a_i,a_j` and therefore has room for only one further non-`A` vertex.  Thus at most one mandatory `B` can miss a fixed pair of `A` vertices.
- Hypothesis (4) follows from linearity. A low vertex nonadjacent to all three `A` vertices must lie in each of their triples. If the three `A`-triples are distinct, two such low vertices would give two distinct triples two common vertices, contradicting linearity. If exactly two of the triples coincide, the two distinct triples have only one intersection vertex. If all three coincide, that triple is already filled by the three `A` vertices. Hence at most one low vertex can miss all three.
- Hypothesis (2) is precisely the definition of the **no-bad-`B`** case.  A bad `B` can occur only when two of the three `A` triples coincide; then it belongs to those two distinct triples (the shared `A` triple and the third `A` triple).

Therefore the lemma closes the tight `q=3` leaf-allocation problem whenever no `B` is nonadjacent to all three `A` vertices.  The complementary bad-`B` case must use one of the forced pair-adjacent `AA` edges.
