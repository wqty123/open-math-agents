# P6T1 PBD(6) exact-cover scan certificate

## Purpose

`pbd6_scan_cert.bin` is a complete preorder trace of the exact-cover branching trie for pairwise
balanced designs on six block indices.  It certifies the completeness of the labeled PBD(6) design
enumeration used by the clique6 classification.

This is a kernel-oriented prototype.  It certifies exact-cover enumeration only; private-fillers,
joint canonical orbits, cost/support filtering, and mapping to the fifteen reconstructed cores are
separate arithmetic layers.

## Fixed enumeration semantics

Indices are `0..5`.  There are15 unordered index pairs, lexicographically ordered.  Candidate
intersection-point cliques are all nonempty subsets of indices of sizes2..6, ordered first by size
and then lexicographically.  There are57 candidate subsets.

At every partial node the checker selects the first uncovered pair in pair order.  It branches over
all candidate subsets that contain both endpoints and are disjoint from already covered pairs.  In
an exact cover this is complete: the first uncovered pair belongs to exactly one design block, and
that block is one of the listed options.

There is no incidence or cost pruning in this certificate.  High-cost/incidence-infeasible leaves
are filtered later by private arithmetic.

## Binary format

All integers are little endian.

```text
bytes 0..3: ASCII "P6T1"
uint8  n                 (=6)
uint8  pair_count        (=15)
uint8  subset_count      (=57)
uint32 node_count        (=1573)

subset_count records:
  uint8 size
  size uint8 index list
  uint16 covered-pair bitmask

then node_count preorder node records:
  uint32 covered-pair bitmask
  uint8 depth
  uint8 status        0=dead, 1=leaf, 2=branch
  uint8 chosen pair   255 for leaves
  uint8 option_count
  option_count uint16 subset indices
```

Each branch option is followed immediately by its child subtree in preorder.  There are no dead
nodes in this instance.

## Current artifact measurements

```text
nodes:       1,573
branches:    1,220
leaves:        353
dead:            0
raw size:   16,097 bytes
xz size:     2,368 bytes
raw sha256: 9de385cd7801fe8f32f328715ef7ab094ac793147b2587471428eeeb22da29de
xz sha256:  9da3297f71a37d64e8f95100ca4a478def6b29ed633f5032fc179edd0fbd0b2b
```

`make_pbd6_scan_cert.py` regenerates the artifact.  `verify_pbd6_scan_cert.py` is self-contained:
it rebuilds the pair/subset tables, recomputes the branching options at every node, checks the exact
tree shape/statuses, and requires exact end-of-file.

## Remaining layers

This certificate does **not** yet certify:

1. canonical unlabeled design types (10);
2. private-count filler enumeration;
3. joint `(design,private)` orbit canonicalization;
4. cost/support terminal filtering;
5. identification with the fifteen reconstructed clique6 cores.

Those layers are smaller arithmetic tables but still need their own kernel-checkable encoding.
