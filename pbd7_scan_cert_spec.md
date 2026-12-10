# P7T1 PBD(7) exact-cover scan certificate

## Purpose

`pbd7_scan_cert.bin` is a complete preorder trace of the exact-cover branching trie for pairwise
balanced designs on seven block indices, with the mathematically justified incidence cap5.  It
certifies the completeness of the labeled PBD(7) design enumeration used by the clique7/Fano
classification.

As with P6T1, private-fillers, joint canonical orbits, cost/support filtering, and core mapping are
separate arithmetic layers.

## Fixed enumeration semantics

Indices are `0..6`.  There are21 unordered index pairs, lexicographically ordered.  Candidate
intersection-point cliques are all subsets of indices of sizes2..7, ordered first by size and then
lexicographically.  There are120 candidate subsets.

At every partial node the checker selects the first uncovered pair in pair order.  It branches over
all candidate subsets that:

1. contain both endpoints;
2. are pair-disjoint from already covered pairs; and
3. do not raise any index incidence above5.

The incidence cap is sound because intersection points are distinct positions in an original large
block, and every original large block has size at most5.  Private positions can only increase the
size, never decrease the incidence requirement.

No subset-size restriction beyond2..7 is needed.  In particular, high-order intersection cliques
are retained and filtered only through incidence/arithmetic.

## Binary format

All integers are little endian.

```text
bytes 0..3: ASCII "P7T1"
uint8  n                 (=7)
uint8  pair_count        (=21)
uint8  subset_count      (=120)
uint32 node_count        (=33328)

subset_count records:
  uint8 size
  size uint8 index list
  uint32 covered-pair bitmask

then node_count preorder node records:
  uint32 covered-pair bitmask
  uint8 depth
  uint8 status        0=dead, 1=leaf, 2=branch, 3=pruned
  uint8 chosen pair   255 for leaves/pruned nodes
  uint8 option_count
  option_count uint16 subset indices
```

Each branch option is followed immediately by its child subtree in preorder.

## Current artifact measurements

```text
nodes:       33,328
branches:    25,716
leaves:       6,436
dead:         1,176
pruned:           0
raw size:   334,331 bytes
xz size:     41,892 bytes
raw sha256: 66b30d77f859ba95b37b29fb0194ad57315494e228193a1a43cb263452e16b02
xz sha256:  fcb748c0c9032ee7fa04216683f7e774ceb4ea058ba47469fc2ba30e727d0037
```

The zero pruned count is expected: incidence is enforced when constructing branch options, so no
child violating incidence≤5 is ever created.  Dead nodes are first-uncovered pairs with no legal
completion option under the cap.

`make_pbd7_scan_cert.py` regenerates the artifact.  `verify_pbd7_scan_cert.py` is self-contained:
it rebuilds the pair/subset tables, tracks incidence along the preorder tree, recomputes branching
options at every node, checks exact statuses/tree shape, and requires exact end-of-file.

## Remaining layers

This certificate does **not** yet certify:

1. canonical unlabeled arithmetic types;
2. private-count filler enumeration;
3. joint `(design,private)` orbit canonicalization;
4. cost/support terminal filtering;
5. the padded-Fano/non-Fano classification.
