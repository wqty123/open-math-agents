# O8T1 order-8 exact-cover scan certificate

## Purpose

`order8_scan_cert.bin` is a complete preorder trace of the monotone-pruned exact-cover DFS for
the unique order8 exact6 complement type

```text
H = C5 + 3K1
G = K3 join C5
```

The certificate lets a checker validate the whole search tree rather than trusting a generator.
It is a prototype kernel-oriented format, not yet a Lean implementation.

## Fixed graph and ordering

Vertices are `0..7`.  `H` has cycle edges `(0,1),(1,2),(2,3),(3,4),(4,0)` and isolated vertices
`5,6,7`.  `G` is its complement and has23 edges.  Edges are ordered lexicographically by vertex
pair.  Candidate cliques are all cliques of `G` of sizes2..5, ordered first by size then
lexicographically by vertex tuple.  There are79 candidate cliques.

## Binary format

All integers are little endian.

```text
bytes 0..3: ASCII "O8T1"
uint8  n                 (=8)
uint8  edge_count        (=23)
uint16 clique_count      (=79)
uint32 node_count        (=8284)
uint32 leaf_count        (=60)

clique_count records:
  uint8 size
  size uint8 vertex indices
  uint32 edge bitmask

then node_count preorder DFS node records:
  uint32 covered-edge bitmask
  8 uint8 incidence degrees
  uint8 status             0=dead, 1=pruned, 2=leaf, 3=branch
  uint8 chosen edge index  255 when not applicable
  uint8 option_count
  option_count uint16 clique indices
```

Every option in a branch node is followed immediately by its child subtree in preorder.  Thus the
tree structure is implicit; no child indices or offsets are needed.

## Branching rule

At a nonterminal node the checker scans uncovered edges in increasing edge-index order.  For each
edge it computes all canonical cliques that:

1. cover that edge;
2. have no already-covered edge; and
3. do not raise any vertex incidence above5.

If some uncovered edge has no options the node is dead.  Otherwise the chosen edge is one with the
fewest available options, with ties broken by scan order.  The stored option list must equal the
recomputed ordered list exactly.

## Pruning and leaf arithmetic

Let `x_v` be the incidence degree of block vertex `v` and define

```text
lcost(x) = Σ cost(max(3,x_v))
lsup(q,x) = q + Σ max(0,3-x_v)
```

where `cost(3)=2`, `cost(4)=5`, `cost(5)=9`.  Since incidences only increase downward, `lcost` is
monotone; nodes with `lcost>23` are status1/pruned.  A node is first tested for `lcost>23`; such a node is PRUNED whether partial or complete.  Thus LEAF means a full edge cover satisfying `lcost≤23`.  The verifier recomputes depth `q` from the tree depth and checks the leaf statistics.

## Current artifact measurements

```text
nodes:          8,284
branch nodes:   5,143
pruned nodes:   3,073
dead nodes:         8
leaves:            60
leaf stats:       (lcost22,lsup11) x30, (lcost23,lsup10) x30
raw size:       141,481 bytes
xz size:         20,300 bytes
raw sha256:     45649c1a010bc9c60ad543a4a4f13ba895c68e09ed0632e386c0b611e6997da0
xz sha256:      f703c74207766f0375ee029d4c2ac7b791b6a87f26f0a3ccc48d49d58cdf44db
```

`make_order8_scan_cert.py` regenerates the artifact; `verify_order8_scan_cert.py` independently
parses it, recomputes the graph/cliques/options/monotone statuses, checks exact EOF, and reproduces
the statistics above.

## Completeness caveat

This certificate proves completeness only relative to the mathematically justified exact-cover
branching theorem: in every exact cover, the first chosen uncovered edge is covered by exactly one
clique, so branching over all available cliques covering that edge is complete.  A Lean kernel
version still needs that theorem and a verified implementation of the same finite checker.
