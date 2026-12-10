# Proof-oriented anchored saturation bitstream v1

This package is a compressed re-encoding of the independently verified anchored saturation certificate.  All bit fields are MSB-first in a byte stream.

## Per-core file `core<ci>.satbin`

The 15 clique-core files are independent.  Core masks and candidate-block lists are **not serialized**; they are reconstructed procedurally:

1. fixed core block masks from `reconstructed_clique6_cores.txt`;
2. all 13-bit masks of size 3–5 whose cost fits the remaining cost and whose pair-set is disjoint from the core pair-set, in increasing integer mask order.

Extension blocks are represented by indices into this deterministic candidate list.

### Header

```text
nodeCount      32 bits
candidateBits   8 bits   (enough bits for candidate indices)
permCount      16 bits
permIndexBits   8 bits
permCount * 33 bits factorial-ranked permutations of 0..12
```

### Trie serialization of the saturated node set

The node set is prefix-closed.  It is serialized as a trie in preorder:

```text
writeNode(tuple):
  if tuple nonempty: write last candidate index in candidateBits bits
  if no children: write 0 in 1 bit
  else: write 1 in 1 bit, then child count in 7 bits,
        then each child recursively in increasing last-index order
```

The root is the empty extension tuple and has no index field. Every trie node, including internal nodes and the root, is a member of the saturated set.

### Saturation witness stream

Immediately after the trie, iterate nodes in the same trie preorder.  For each node of depth <5, iterate all legal one-block candidate additions in increasing candidate-index order.  Legality is exactly:

```text
candidate not already present
cost + candidateCost <= 23
candidate pair-set disjoint from current pair-set
```

If the sorted child tuple is already in the trie, consume no bits. Otherwise consume `permIndexBits` bits giving an index in the local permutation table. The referenced permutation must:

1. be a permutation of 0..12;
2. map the fixed core block multiset to itself;
3. map the sorted child extension tuple exactly to a tuple present in the trie.

No canonicality or group-completeness claim is needed.

### Terminal witness stream

Immediately after the saturation witness stream:

```text
supportValidCount 32 bits
piTableCount     16 bits
piIndexBits       8 bits
piTableCount * 33 bits factorial-ranked vertex permutations of 0..12
```

Then iterate trie nodes in preorder, keeping only those whose union support has size at least 12. For each:

```text
1 bit type
type 0: piIndexBits bits local index into piTable
type 1: 4m bits block colors followed by 4e bits uncovered-pair-edge colors
```

Type 0 is a compressed round-robin witness using the embedded vertex permutation.  Unlike the original ARCW1 stream, the injective block-color assignment is **not stored**.  A kernel checker should recompute/verify an SDR of the safe-color lists; existence of the assignment is enough because colors may be used exactly as assigned. Type 1 retains the full direct residual-empty coloring and is used only 4 times (all in core0).

## Verified conversion status

`verify_proofcert.py` redecodes every per-core file, reconstructs candidates/nodes, replays every legal addition, validates each witness permutation as a core automorphism and validates that the image child is in the trie. Result for all 15 cores: no bad nodes/witnesses, exact terminal-support counts, and exact end-of-stream alignment.

Compressed sizes:

```text
core0   216,597 bytes   (12,414 nodes; 112,315 indirect)
core9   120,708 bytes   (13,383 nodes;  78,277 indirect)
core13  109,258 bytes   ( 6,375 nodes;  43,863 indirect)
all15   455,561 bytes total
```

The three dominant cores therefore fit separately below the 512 KiB source scale even after hex expansion (core0 about 432 KiB hex chars), before Lean scaffolding.  The 12 small cores are negligible and can be grouped.

## Self-contained status

Version 2 embeds the actually used round-robin vertex permutations as factorial-ranked permutations, so no external permutation library is needed. `verify_proofcert_v2_full.py` validates both the saturation layer and every terminal coloring witness, including recomputation of type-0 SDR assignments. All 15 cores pass with `bad=[]` and `term_bad=[]`.
