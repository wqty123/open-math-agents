# Order8 lowclique kernel certificate report

Artifact: `Order8LowcliqueKernelCert.lean` (623 lines, 49,913 bytes), standalone core-Lean file with no imports.

## Kernel result

Command:

```bash
cd /home/ubuntu/repos/open-math-agents/.oma/formal-conjectures
/usr/bin/time -f 'TIME %e RSS %M' timeout 180 lake env lean Order8LowcliqueKernelCert.lean
```

Result:

```text
rc: 0
TIME 13.76 seconds
RSS 1,281,912 KiB (about 1.28 GiB)
```

Axiom output:

```text
'Order8BitDFS.candidate_clique_table_valid' depends on axioms: [propext]
'Order8BitDFS.aggregate_certificate_data' depends on axioms: [propext]
'Order8BitDFS.exceptional_aggregate_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order8BitDFS.exceptional_aggregate_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Order8BitDFS.edge_candidate_lists_valid' depends on axioms: [propext]
'Order8BitDFS.TreeScan.exception_tree_node_counts' does not depend on any axioms
'Order8BitDFS.TreeScan.order8_exception_tree_scans_valid' depends on axioms: [propext]
```

No `sorry`, no `native_decide`, no added axioms.

## What is kernel-checked

1. `candidate_clique_table_valid`
   - enumerates all 256 vertex masks of the order-8 graph;
   - confirms exactly 79 cliques of sizes 2..5;
   - confirms the candidate edge-mask table is exactly that set;
   - confirms every row's incidence and aggregate-shape payload is consistent with its vertex mask;
   - confirms every shape row has the correct `(AA,BB,AB)` internal-edge contribution;
   - `edge_candidate_lists_valid` confirms the per-edge candidate lists are duplicate-free and exactly match the edge bits of the 79 candidate rows;
   - `adjacency_table_is_C5_join_K3` confirms the adjacency table is the intended join graph.

2. `aggregate_certificate_data`
   - replays the bounded integer enumeration of aggregate shape-count vectors;
   - confirms exactly 63 solutions of the AA/BB/AB edge-count equations;
   - confirms every listed vector satisfies the equations;
   - applies the combined-incidence arithmetic filter and confirms exactly six exceptional vectors survive;
   - `mem_enumAggregates_of_valid` proves that every nonnegative integer solution of the three exact edge equations occurs in the bounded enumeration;
   - `exceptional_aggregate_complete` lifts this to a quantified theorem: every valid shape-count vector passing the arithmetic filter is one of the six explicit exceptions;
   - `exceptional_aggregate_iff` makes the classification exact: membership in the six-vector exception list is equivalent to the three equations plus the arithmetic filter.

   The arithmetic filter is a sound relaxation: exact split A/B incidence implies the combined incidence filter. Its cost analysis uses the fact that cost≤23 permits only `(n4,n5) = (0,0),(1,0),(2,0),(0,1)` for incidence-4/5 counts. This relaxation still leaves exactly the same six cases as the sharper split calculation.

3. `order8_exception_tree_scans_valid` / `exception_tree_node_counts`
   - validates six explicit first-uncovered-edge exact-cover search trees;
   - kernel-checked tree node counts are exactly `112, 53, 98, 326, 245, 72`, total `906`;
   - each tree has zero exact-target-shape solutions;
   - the validator recomputes the first uncovered edge, candidate options, incidence pruning, cost pruning, and shape-count pruning rather than trusting the tree structure.

## Exceptional vectors, in certificate order

```text
(aa,ab,bb,aab,abb,bbb,aabb,abbb,aabbb)  nodes
(0,1,1,3,0,0,2,0,0)                     112
(0,1,0,4,0,0,0,0,1)                      53
(1,1,0,1,0,0,3,0,0)                      98
(1,1,0,2,1,0,2,0,0)                     326
(1,3,0,3,0,0,0,0,1)                     245
(2,3,0,0,0,0,3,0,0)                      72
```

## Remaining semantic integration gaps

This is a kernel certificate for the finite computation, not yet a fully integrated mathematical proof inside the Erdos19 development. The remaining gaps are interfaces rather than further enumeration:

1. prove in Lean that every geometric clique cover induces the AA/BB/AB aggregate equations and the stated shape counts (the integer-solution side of those equations is now quantified-complete);
2. prove the extraction from linear block intersections to exact edge clique covers;
3. connect the order-8 graph structural classification (`C5 join K3`) to this finite certificate;
4. justify externally in the proof text why incidence≤5 and cost≤23 are valid in the lowclique branch (they are the standing branch constraints, not derived inside this file);
5. integrate the conclusion into the lowclique critical-core reduction.

## Cost comparison

The artifact uses no imports at all: every type is core `Nat`/lists. Replacing the original full `import Mathlib` cut total memory from about 7.9 GiB to about 1.2 GiB. The full-mathlib baseline alone was 8.69 seconds/6.78 GiB before any certificate evaluation.

## Cost comparison

The earlier direct bit-DFS replay of the unseparated scan did not finish within 120 seconds and exceeded 17 GiB RSS before timeout. The aggregate/tree certificate completes all six exceptional scans and the arithmetic layer in 13.76 seconds with about 1.28 GiB RSS.
