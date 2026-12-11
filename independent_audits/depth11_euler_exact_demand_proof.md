# Depth-11 pure-triple exact-demand factor proof skeleton

This note records the proposed mathematical core for the depth-11 pure-triple case of `StrongLowMatchingEndpoint`.

## Setting

Assume a pure-triple depth-11 configuration:

- there are exactly \(T=11\) large blocks, all of size \(3\);
- the family is linear, so two vertices occur together in at most one triple;
- every vertex is in at least one triple;
- the pair graph \(G\) has an edge \(uv\) exactly when \(u,v\) do not occur together in any triple.

Let \(r(v)\) be the number of triples through \(v\). Then

\[
  \deg_G(v)=12-2r(v).
\]

Hence all degrees of \(G\) are even. A vertex is **high** when \(\deg_G(v)\ge 8\), equivalently \(r(v)\in\{1,2\}\). Write

- \(q=n_1=\#\{v:r(v)=1\}\), so these vertices have degree \(10\);
- \(n_2=\#\{v:r(v)=2\}\), so these vertices have degree \(8\);
- \(h=q+n_2\);
- all remaining vertices are low and have degree at most \(6\).

The exact strengthened demand for the uncolored subgraph is

\[
  t(v)=\deg_G(v)-7+r(v)
\]

for high vertices. Thus

\[
  t(v)=4 \quad (r(v)=1,\ \deg_G(v)=10),\qquad
  t(v)=3 \quad (r(v)=2,\ \deg_G(v)=8).
\]

Low vertices have no lower demand, only the global upper bound \(4\).

## Euler alternating half-selection

Every connected component of \(G\) is Eulerian, since all degrees are even. Moreover, every vertex of degree at least \(8\) lies in a component of size at least \(9\); since the whole graph has only \(13\) vertices, two such components cannot be disjoint. Hence all high vertices lie in one and the same component. Choose an Euler circuit in each component. In this unique component containing the high vertices, if it contains a degree-10 vertex, choose one such vertex as the source. Alternate the edges of each circuit into two classes. If the circuit has odd length, choose the class for which the source receives one fewer incident edge.

Every non-source vertex receives exactly half of its incident edges. The source of an odd-length circuit receives half-minus-one. Therefore the resulting subgraph \(H_0\subseteq G\) has the following properties:

- every degree-8 high vertex has \(H_0\)-degree \(4\), except possibly a source degree-8 vertex in a component with no degree-10 vertex, where it may have degree \(3\), which is already sufficient;
- every unprocessed degree-10 high vertex has \(H_0\)-degree \(5\), except the chosen source in an odd circuit, which may already have degree \(4\);
- every low vertex has \(H_0\)-degree at most \(3\), hence at most \(4\).

No connectivity exception needs special treatment: if a degree-10 vertex is the source of an odd circuit, it is already corrected.

## Correction of degree-10 vertices

A degree-10 vertex starts with degree \(5\) in \(H_0\), one more than required. Degree-8 vertices start with degree \(4\), one more than their exact demand \(3\), so each has one usable deletion buffer. Deleting edges never harms low vertices.

Process degree-10 vertices one at a time. If the current vertex has already dropped to degree \(4\), skip it. Otherwise it still has degree \(5\) and hence five distinct selected neighbors.

### Case \(q\le 3\)

At the current step:

- at most \(q-1\le2\) degree-10 vertices have already been corrected, and those endpoints cannot lose another edge;
- at most \(q-1\le2\) degree-8 buffers have been consumed, since every earlier step deletes only one edge and each such deletion consumes at most one degree-8 buffer.

Thus at most four of the five distinct selected neighbors are forbidden endpoints. One neighbor remains that is a low vertex, a degree-8 vertex with unused buffer, or an uncorrected degree-10 vertex. Delete that selected edge. The current degree-10 vertex drops from \(5\) to \(4\); if the other endpoint is an uncorrected degree-10 vertex, it is corrected as well. A degree-8 endpoint drops only from \(4\) to \(3\), still meeting its demand.

### Case \(q\ge4\)

If a currently uncorrected degree-10 vertex has no selected edge to a low or degree-10 vertex, all five of its distinct selected neighbors are degree-8 vertices. This is impossible whenever \(n_2\le4\). The counting theorem in the next section implies that \(q\ge4\) can occur only with \(n_2\le4\). This direct-edge property is dynamic, not merely initial: a selected edge from the current vertex \(x\) to a low vertex cannot have been deleted during the correction of another degree-10 vertex, since \(x\) is not its endpoint; and if an edge \(xy\) to another degree-10 vertex was deleted, then \(x\) itself was an endpoint of that deletion and is already corrected. Hence every still-uncorrected degree-10 vertex retains a direct deletable edge in this case, without touching any degree-8 vertex.

## Uniform high-count counting theorem

The following counting argument supplies the missing count-type restriction.

Let \(e_{HH},e_{HL},e_{LL}\) be the numbers of pair-graph edges with two high endpoints, one high and one low endpoint, and two low endpoints. The high endpoint degree sum is

\[
  P_H=10q+8n_2=8h+2q.
\]

The total number of triple incidences is \(3T=33\). Since high vertices account for

\[
  I=q+2n_2=2h-q
\]

triple incidences, low vertices account for \(33-2h+q\). Therefore the low endpoint pair-degree sum is

\[
  P_L=12(13-h)-2(33-2h+q)=90-8h-2q.
\]

Endpoint counting in the pair graph gives

\[
  2e_{HH}+e_{HL}=P_H,\qquad e_{HL}+2e_{LL}=P_L,
\]

hence

\[
  e_{HH}-e_{LL}=\frac{P_H-P_L}{2}=8h+2q-45.
\]

Let \(m=\binom h2-e_{HH}\) be the number of high-high pairs absent from the pair graph, equivalently the number of high-high pairs contained in triples. Since \(e_{LL}\ge0\),

\[
  m\le D:=\binom h2-(8h+2q-45).
\]

A triple containing two high vertices consumes one missing high-high pair and contributes one extra high incidence beyond the baseline of one high incidence per triple. A triple containing three high vertices consumes three missing high-high pairs and contributes two extra high incidences. Therefore extra high incidence is at most one per missing high-high pair, so

\[
  I=2h-q\le T+m\le 11+D.
\]

Substituting \(D\) gives

\[
  q\le \binom h2-10h+56.
\]

More explicitly, if \(r_j\) is the number of high vertices in the \(j\)-th triple, then

\[
  I=\sum_{j=1}^{11} r_j
   \le 11+\sum_{j=1}^{11}\max(r_j-1,0)
   \le 11+\sum_{j=1}^{11}\binom{r_j}{2}
   \le 11+m.
\]

The last inequality uses linearity: the high-high pairs coming from different triples are distinct, and every such pair is absent from the pair graph.

Consequently:

- \(h=8\) implies \(q\le4\); if \(q=4\), then \(n_2=4\);
- \(h=9\) implies \(q\le2\);
- \(h=10\) or \(11\) implies \(q\le1\);
- \(h\ge12\) is impossible already because \(P_L=90-8h-2q<0\).

For \(h\le7\) and \(q\ge4\), one has \(n_2=h-q\le3\). Together with the cases above, every \(q\ge4\) case has \(n_2\le4\), as required for direct deletion. Every remaining case has \(q\le3\) and is handled by the greedy buffer count.

## Resulting uncolored factor theorem

After the correction step, the resulting subgraph \(H\subseteq G\) satisfies

\[
  \Delta(H)\le4,
\]

\[
  \deg_H(v)\ge4 \quad (r(v)=1),\qquad
  \deg_H(v)\ge3 \quad (r(v)=2).
\]

Equivalently, for every high vertex,

\[
  \deg_H(v)\ge \deg_G(v)-7+r(v),
\]

while low vertices need no lower demand.

**Important correction (2026-12-11):** the Euler construction closes only this *uncolored* degree factor. It does **not** by itself close `StrongLowMatchingEndpoint`. If an edge \(uv\) is assigned a color forbidden at \(u\) but not at \(v\), deleting it still removes an incident edge at \(v\); that loss cannot be charged to \(r(v)\). Thus the following older inference is invalid:

> Delete every edge whose color is forbidden at either endpoint. Since the coloring is proper, at most \(r(v)\) incident edges at \(v\) are deleted.

That statement controls only colors forbidden at \(v\) itself. The separate compatible-coloring problem remains open: one must properly color (or otherwise construct) low-edge layers so that every high vertex retains enough incident edges after colors forbidden at either endpoint are removed. In particular, an edge with \(|F(u)\cup F(v)|=5\) is completely unusable in every color, so uncolored degree lower bounds alone are insufficient.

## Lean-formalization units

The proof decomposes into the following finite units:

1. pure-triple incidence arithmetic \(\deg_G(v)=12-2r(v)\);
2. existence of Euler circuits in even connected finite graphs;
3. alternating edge classes of an Euler circuit and the source defect bound;
4. the greedy five-neighbor correction argument;
5. the high-count inequality \(q\le\binom h2-10h+56\);
6. a still-open compatible low-coloring layer; ordinary Vizing coloring plus deletion-counting is insufficient because cross-endpoint forbidden colors are not controlled.
