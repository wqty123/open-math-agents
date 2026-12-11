# Leaf/hub route to compatible StrongLowMatching (depth 11, pure-triple rows)

## 1. Exact leaf/hub model

For a depth-11 pure-triple row, classify pair-graph vertices by large replication number:

- `A`: rep1, pair degree 10, required low degree 3;
- `B`: rep2, pair degree 8, required low degree 1;
- `L`: rep≥3, pair degree ≤6, required low degree 0.

The current strongest structural target is:

> Choose a proper large-block 5-coloring and a compatible low-edge cover whose underlying graph has:
> - degree exactly 3 at every `A`;
> - degree exactly 1 at every `B`;
> - degree at most 1 at every low vertex.

Thus every vertex of degree greater than 1 is an `A`-hub.  Edges among non-`A` vertices are isolated; edges from non-`A` vertices to `A` are leaf edges.  The only nontrivial coupling comes from `AA` edges.

Experimental status (lex large coloring):

- compatible exact model, low cap 1: depth11 first 500/500 feasible;
- minimizing `AA` edges: most rows need none;
- uncolored no-AA independent-star support for `h≥7,q≤3`: first 1000/1000 feasible;
- all seven exceptional h7 AAA-missing-triangle rows have tight no-AA leaf solutions using low leaves.

## 2. Counting constraints

Let `e` be the number of selected `AA` edges.  The number of residual leaf ports at `A` is

\[
P=3q-2e.
\]

There are `13-q` non-`A` vertices, all of capacity at most one.  Hence

\[
3q-2e\le 13-q,
\qquad
e\ge \left\lceil\frac{4q-13}{2}\right\rceil.
\]

In particular:

- `q≤3`: no `AA` edge is forced;
- `q=4`: at least two `AA` edges;
- `q=5`: at least four `AA` edges.

At equality there is only one free non-`A` vertex, so no internal non-`A` matching edge can be used.  Consequently, in the tight cases all mandatory `B` vertices must occur as leaves of `A`.

## 3. q=3 tight allocation: no bad `B`

For `q=3`, no-`AA` leaf allocation is a bipartite problem on ten non-`A` vertices.  The file `q3_tight_allocation_proof.md` gives a complete Hall proof under four geometric hypotheses:

1. every `A` misses at most two non-`A` vertices;
2. every mandatory `B` is adjacent to at least one `A`;
3. for every pair of `A` vertices, at most one mandatory `B` misses both;
4. at most one low vertex misses all three `A` vertices.

The proof expands each `A` into three port clones, adds one dummy vertex adjacent to all low vertices, and proves a 10-by-10 perfect matching by Hall.  The dummy accounts for the one low vertex left unused.

The geometric hypotheses follow in depth-11 pure-triple rows from rep-counts and linearity:

- rep1 vertices have only two triple mates;
- a mandatory `B` missing a pair of `A` vertices lies in the intersection of their unique triples;
- distinct triples intersect in at most one vertex;
- a low vertex missing all three `A` vertices would have to lie in all three corresponding triples, and linearity allows at most one such vertex in the relevant cases.

## 4. q=3 tight allocation: bad `B`

A bad `B` is a mandatory vertex nonadjacent to all three `A` vertices.  It can occur only in a rigid configuration

\[
T_{12}=\{a_1,a_2,\beta\},\qquad T_3=\{a_3,\beta,x\}.
\]

Then:

- `a1,a2` are complete to `R=U\setminus\{\beta\}`;
- `a3` misses at most `x` in `R`;
- `β` misses only `x` in `R`;
- `a3` is pair-adjacent to both `a1,a2`.

Choose the forced `AA` edge `a1a3`.  Residual capacities are `(2,3,2)`, total seven.  In the relevant depth-11 types `h=7,8,9`, the remaining mandatory `B` vertices number at most five and can all be assigned to the completely connected `a1,a2`.  The two residual ports of `a3` are filled by adjacent low leaves.  Exactly two low vertices remain unused; choose one different from `x` as the partner of `β`.

This gives an explicit support: one `AA` edge, all other mandatory `B` vertices as leaves of `a1/a2`, low leaves filling the remaining ports, and one final `β`-low edge.

The only non-self-contained input is the finite type restriction `q=3 ⇒ h≤9`, currently taken from the depth-11 census; it should be replaced by a counting proof.

## 5. q=4/q=5 outlook

At minimum `AA` count:

- `q=4,e=2`: ports 8, non-`A` vertices 9, one free;
- `q=5,e=4`: ports 7, non-`A` vertices 8, one free.

Thus both are again tight bipartite leaf-allocation problems after a suitable `AA` core is fixed.  In the first 200 relevant census rows, uncolored min-`AA` leafhub supports exist with exactly these lower bounds:

```
(h,q,eAA) count
(7,4,2) 197
(8,4,2) 2
(7,5,4) 1
```

The dense `A`-induced graph should make the `AA` core easy to choose:

- `q=4`: either two disjoint `AA` edges or a two-edge path;
- `q=5`: a Hamilton path has exactly four edges; every 5-vertex graph of minimum degree at least 2 has a Hamilton path (exhaustively checked, and should have a short longest-path proof).

The remaining allocation lemmas are finite but more involved than q=3 because residual `A` capacities are nonuniform.  They should use the same dummy-perfect-matching method.

## 6. Coloring layer

Once the support is leaf/hub, list-edge-coloring is no longer a general subcubic problem:

- isolated non-`A`–non-`A` edges are independently colorable;
- leaf edges conflict only at their `A` hub;
- if no `AA` edges are present, different hubs are independent;
- each hub needs a system of distinct representatives for at most three edge lists.

Thus the coloring problem reduces to local hub SDR plus the small `AA` coupling in q4/q5 or bad-`B` cases.  Width-1 edges are not automatically fatal: a width-1 leaf edge merely forces its singleton color at the hub.

Crucially, the proper large-block coloring is part of the construction.  Fixed lex-coloring obstructions are not intrinsic; random proper recoloring immediately repairs representative width bottlenecks and the q3/no-AA lex failure.  The correct existence statement must therefore quantify over large colorings as well as supports.

## 7. Immediate missing pieces

1. Finish q4/q5 residual bipartite allocation lemmas.
2. Prove the finite type restrictions (especially `q=3⇒h≤9` and the exact `(h,q)` census constraints) by counting rather than scan.
3. Formulate the hub-SDR/list-diversity lemma, using the freedom to choose the large coloring.
4. Extend the analysis from depth-11 pure-triple rows to depth8–10 mixed-size rows or isolate that case split.

## 8. Missing-degree exchange and q4/q5 finite cases

A rep1 vertex has exactly two nonneighbors among the other twelve vertices.  If `miss_A(a)` of those are other `A` vertices and `miss_U(a)` are non-`A` vertices, then

\[
miss_U(a)=2-miss_A(a).
\]

Thus a sparser `A`-induced graph makes the `A` vertices more complete to the leaf universe `U`; a denser `A`-induced graph supplies more `AA` core edges.  This exchange is the main reason the finite case analysis is tractable.

### q4 bad-`B` collapse

If a mandatory `B` vertex `β` misses all four `A` vertices, its two triples must have the form

\[
\{\beta,a_1,a_2\},\qquad \{\beta,a_3,a_4\}.
\]

Hence the only missing `AA` pairs are `a1a2` and `a3a4`; the `A`-induced pair graph is the 4-cycle formed by the other four edges.  Selecting that cycle gives every `A` two degrees inside the core and leaves only one leaf port per `A`.  Moreover `β` has used all four of its missing incidences on the `A` vertices, so it is adjacent to every non-`A` vertex.  The bad-`B` case is therefore easy, not exceptional.

### q5 finite graph classes

For `q=5`, `G[A]` has minimum degree at least 2.  If it has a Hamilton cycle, selecting the five cycle edges leaves only one leaf port at each `A`, so leaf allocation is very loose.  The finitely many non-Hamiltonian 5-vertex minimum-degree-2 classes are close to `K_{2,3}` or the butterfly graph; their extra internal missingness makes the `A` vertices even more complete to `U` by the exchange formula above.  Thus q5 should be a finite case check rather than a general factor theorem.


## 9. Colored q3 matching reduction and dead-low correction

For `q=3`, colored tight leaf allocation can be tested directly rather than in two separate stages.  Each `A` has four colors not forbidden by its unique large block.  Since it needs exactly three leaf colors in the no-AA case, choose one color to omit at each `A`; there are only `4^3=64` global choices.  After the choice, regard every surviving pair `(a,c)` as a colored port.  Connect `(a,c)` to a non-`A` vertex `x` exactly when `ax` is a pair edge and `c` is available at both endpoints.  A perfect matching in the resulting `10×10` bipartite graph, with one dummy absorbing the unique unused low vertex, is exactly a colored no-AA tight leaf allocation.

This reduction shows why rep5 vertices matter.  A rep5 low vertex is incident to all five large colors, so every pair edge through it is color-dead.  If `r5` is the number of such vertices, they should be deleted from the usable leaf universe.  The colored counting inequality is therefore

\[
3q-2e(AA)\le 13-q-r5,
\qquad
e(AA)\ge \left\lceil\frac{4q-13+r5}{2}\right\rceil .
\]

In particular, for q3:

- `r5=0`: no-AA leaf allocation is possible in principle, with one free non-A slot;
- `r5=1`: no-AA is a zero-slack boundary case and may fail because of color patterns;
- `r5=2`: no-AA is counting-impossible, so at least one AA edge is forced.

Experimental scan of the first 100 depth11 rows with `h≥7,q=3` under the lexicographic large coloring:

- omit-color tight matching succeeds in 79/100 (minor script-count variations aside);
- every failure has at least one rep5/dead low vertex;
- all failures have two or three available AA edges;
- a one-AA-edge repair in which every mandatory `B` remains an `A`-leaf repaired 20 of 21 failures;
- the remaining row was still feasible in the exact lowcap model, but used two AA edges and one internal `BB` edge.

Thus the q3 colored theorem should split into:

1. a no-dead-low/no-AA rainbow matching case;
2. a one-dead-low zero-slack diversity case;
3. a forced-AA exception case when `r5≥2` or the zero-slack color pattern fails.


## 10. Canonical triangle/exact-3-B-leaf construction for q3 aa-complete

The q3 aa-complete branch now has a much sharper canonical form:

\[
\text{AA triangle} + \text{exactly three }B\text{-leaves} + \text{internal matching for the remaining }B.
\]

No low vertex is needed as an `A`-leaf filler.  The three leaf `B` vertices are bijected to the three `A` hubs.  Every `A` then has degree \(2+1=3\), every `B` degree1, and all low vertices have degree at most1.

### Uncolored allocation

The allocation proof is now very small:

1. Every `B` has degree at least5 inside the ten-vertex non-`A` universe.  Indeed a rep2 vertex misses exactly4 of the other12 vertices, and in the aa-complete case at most2 of those missing vertices can be `A` vertices.
2. Any set of at most3 `B` vertices satisfies Hall into the three `A` hubs:
   - each `B` is adjacent to at least one `A`, otherwise its two triples would force two `A` vertices into one triple;
   - two `B` vertices cannot have the same unique `A` neighbor, since then they would both lie in the intersection of the other two `A`-triples;
   - three `B` vertices cannot have their neighbor union inside two `A` vertices, since the third `A`-triple has only two non-`A` positions.
3. For h7, after choosing three `B` leaves only one `B` remains.  It has at least two low neighbors because there are only three other `B` vertices.  For h8 two `B` remain; either use a `BB` edge or distinct low partners.

The only color-sensitive geometric interface remaining in this allocation is the h7 single leftover `B`: one must choose a leftover `B` having at least one color-compatible low neighbor.  Experimentally every scanned row has such a good `B` (random sample 377/377 rows).  For rep3/rep4 lows the compatibility criterion is explicit:

- rep3 low `x` is compatible with `B` iff `F(B)` intersects `F(x)`;
- rep4 low `x` with unique available color `g` is compatible with `B` iff `g\notin F(B)`;
- rep5 lows are dead.

### Finite five-color lemma

The coloring of the triangle-plus-three-`B`-leaf core is now independent of geometry.  Exhaustive finite verification over five colors shows:

> If each `A` forbids one color and each leaf `B` forbids two colors, then the AA triangle can be properly edge-colored so that after deleting the two core colors at each hub, each pendant `B` leaf still has an available color.

The Python verifier checks all \(125000\) abstract cases in `/home/ubuntu/finite_color_lemmas.py`.  A kernel-checkable Lean version should replace the script in the final proof, but mathematically this is now a finite five-color lemma rather than a general list-edge-coloring problem.

Integrated exact search confirms the full construction in the first200 scanned q3 aa-complete rows: 200/200 feasible under the fixed lexicographic large coloring (`/home/ubuntu/test_exact3_colored_canonical.py`).


## 11. Census-guided q3/q4/q5 architecture

Full depth11 type census sharply restricts the remaining cases.

### q3 census

For h≥7/q3, adjacent-AA counts are:

- adj3/triangle: h7 38735, h8 3153;
- adj2/one missing AA pair: h7 5812, h8 365;
- adj0/AAA missing triangle: h7 7, h8 0;
- adj1 does not occur.

This is consistent with the missing graph being a disjoint union of cliques generated by equality of the unique triples incident to rep1 vertices.

Consequently q3 splits into:

1. **adj3 canonical triangle** — the overwhelming majority;
2. **adj2 AA-path tree** — a smaller but substantial branch;
3. **adj0 AAA** — only seven exceptional rows, suitable for finite certificates or the previously proved tight leaf allocation.

### adj3 branch status

The canonical form is:

\[
\text{AA triangle}+3\text{ distinct }B\text{-leaves}+\text{internal matching for leftover }B.
\]

Uncolored B allocation is essentially proved.  Triangle+3B coloring is reduced to explicit 4–5 line tables of candidate core colorings in the three f-pattern classes.  The only remaining h7 geometric/color interface is the existence of a good leftover `B` with a color-compatible low neighbor for its internal `BL` edge.  In h8 a `BB` edge suffices and no such interface remains.

### adj2 branch status

If exactly one AA pair is missing, the two nonadjacent `A` vertices share the same triple.  Hence a `B` missing one of them misses both; at most one such bad `B` exists.  This makes the capacitated leaf allocation with center cap1 and endpoint caps2 almost trivial.

Experimentally, forcing the full AA path and using only leaf edges is compatible-feasible in all tested non-bad rows.  The resulting graph is a tree:

\[
\text{AA path}+\text{all }B\text{ as leaves}+\text{one low filler in h7}.
\]

The remaining difficulty is a finite tree list-coloring lemma with diversity constraints; there are abstract bad list patterns, so geometry/allocation freedom must be used.  There is exactly one known full-scan bad-B exception row, and it is already covered by the older single-AA bad-B witness pattern.

### q4 census

All depth11 h≥7/q4 rows contain a Hamiltonian 4-cycle in the `A`-induced pair graph:

- h7/q4: 2082/2082;
- h8/q4: 34/34.

The missing graph classification explains why this is plausible: the only q4 shape without a 4-cycle is the star caused by three `A` vertices sharing one triple.  That shape apparently does not occur in depth11 h≥7 rows; if encountered abstractly it can be treated as a separate dense-to-`U` exception.

Canonical q4 target:

\[
\text{AA }C4+\text{one leaf at each }A.
\]

For h8 this gives exactly four leaf slots for four `B` vertices and no low filler.  For h7 there are three `B` leaves and one low filler.  Because the core is an even cycle, the cycle list-coloring obstruction is much milder than in the triangle case.

### q5 census

There are only ten depth11 h≥7/q5 rows.  In all ten, the `A`-induced graph is complete `K5`; in particular it has a Hamiltonian 5-cycle.  These rows are suitable for direct finite certification.


## 12. New finite coloring certificates and large-coloring freedom

### aaCount2 endpoint-width3 theorem

For the AA-path tree core, exhaustive finite enumeration over all structured core lists and width2/3 pendant leaf lists shows:

\[
10{,}880{,}000/10{,}880{,}000
\]

endpoint cases are list-edge-colorable when every pendant leaf has width at least2 and at least one endpoint leaf has width at least3.  The endpoint condition is essential; counterexamples exist when the only width3 leaf is at the center.

Thus the adj2 coloring goal is not general list diversity but the following much simpler existential condition:

> choose the large-block coloring and leaf allocation so that some endpoint `A` has a leaf of width at least3.

In fixed lex colorings this fails for some h7 rows, but in the first100 rows randomized proper recolorings always found one within20 random trials.  This suggests using large-coloring freedom as an existential variable rather than proving width properties for a fixed coloring.

### q4 exact canonical tests

Exact canonical q4 search fixing a Hamiltonian `C4`, assigning all `B` vertices as leaves, and adding one low filler in h7 succeeded in the first200 rows even when the filler was allowed width1.  Therefore q4 is close to a finite allocation-plus-coloring certificate.  For h8 the four `B` leaves exactly fill the four leaf slots and every `A–B` leaf has width at least2, so the universal `C4` finite theorem closes coloring once injection exists.

### badB counting in the triangle branch

Under lex coloring, the full h7/q3/aaTriangle census of 38735 rows has badB counts

```
0: 34712
1: 3990
2: 33
```

No row had all four `B` vertices bad.  More importantly, exact-3 canonical allocation does not need a strong badB count theorem: because only three `B` leaves are needed, all bad `B` vertices can be included among the leaves unless **all four** are bad.  Thus the sole triangle/h7 coloring-geometric endpoint is:

> there exists a proper large coloring for which at least one `B` has a color-compatible low neighbor.

The large coloring may be chosen with the construction; it is not fixed in advance.


### aaCount2 uncolored allocation proof

Let the missing AA pair be the endpoints `x,z` and let `y` be the center.  Since `x,z` miss each other, their unique triple is the same triple `T0`.  `T0` has size3 and therefore has only one non-`A` position.

* A `B` outside `T0` is adjacent in the pair graph to both endpoints.
* At most one `B` lies in `T0`.  Such a `B` misses both endpoints.  It is either center-only, or bad when it also lies in the center triple `T_y`.
* Excluding the bad case, a `T0` leaf uses the center slot and every other `B` can go to either endpoint.
* If there is no `T0` leaf, all `B` vertices are adjacent to both endpoints.  In h8 there are five `B` vertices, so one must use the center slot.  At most two `B` vertices lie in `T_y` and hence miss the center, so at least three are center-adjacent; choose one.

Thus the capacitated uncolored tree allocation is proved in the no-badB main case.  The unique badB exception is precisely the case where the sole `T0` vertex also lies in `T_y`.


### Packing proof of disjoint B-triples in aaCount2

Let `T0={x,y,z}` be the triple shared by the two endpoints, where `z` is its unique non-`A` vertex.  Every other triple meeting `T0` must pass through `z`; hence the number of triples disjoint from `T0` is `d=11-r(z)`, one of `9,8,7,6`.

Suppose all these disjoint triples avoided `B`.  They would use only the center and low vertices.  Linearity makes their internal pairs distinct, so `m` such triples on `v` available vertices need `3m ≤ binom(v,2)`.

* h8: `v=1+5=6` and `d≥6`, impossible since `18>15`.
* h7: `v=1+6=7`.  `d=9,8` violate the pair bound.  `d=7` would be an STS(7), impossible because the center has replication1 rather than3.  For `d=6`, the center occurs in at most one triple; if unused the six triples need18 pairs on six lows, and if used once the remaining five triples would form an STS(6), impossible since each vertex would have odd degree5.

Therefore some triple disjoint from `T0` contains a `B`.  If such a triple can be given the color of `T0` in a proper large coloring, its `B` vertices provide endpoint width3 leaves.  Thus adj2 is reduced to a small precoloring-extension theorem.

### q4 full computational status

The exact canonical `C4` construction—Hamiltonian AA-cycle, all `B` vertices as leaves, plus one low filler in h7—was checked with exact list-coloring backtracking on all depth11 h≥7/q4 rows.  All **2116/2116** rows are feasible.


### h7 triangle BB-internal alternative avoids good-B

The h7/q3 triangle branch can use

\[
\text{AA triangle}+2 B\text{-leaves}+1\text{ low filler}+1 BB\text{ internal edge}.
\]

The uncolored `B` allocation is forced by the maximum matching structure.  Since `b=4` is even, the maximum matching leaves either0 or2 unmatched vertices.  If it is perfect, keep one matching edge as the internal BB edge and use the endpoints of another matching edge as the two `B` leaves.  If two vertices are unmatched, they are exactly the two `B` leaves and the unique matching edge is internal.  The two leaf `B` vertices inject into distinct `A` hubs by the same small Hall lemma.

Consequently the BL/good-B problem disappears.  The only color-sensitive geometric condition is that the remaining `A` slot have a low filler of width at least2.  Under a fixed lexicographic large coloring this holds in **38561/38735** full census rows; the first few exceptions are immediately repairable by random proper recoloring.  Thus the remaining problem is an existential large-coloring/filler lemma or a finite width1 exception analysis, not the much harder good-B problem.

For h8/q3 triangle, `b=5` and exactly three `B` leaves suffice.  Breaking at most one matching edge gives three leaf `B` vertices and leaves the remaining two `B` vertices paired by a BB edge.  Hence no low filler or BL edge is needed.  Since every `A–B` leaf has width at least2 and every BB edge has nonempty color list, the triangle finite coloring table closes this branch once the leaf injection exists.

