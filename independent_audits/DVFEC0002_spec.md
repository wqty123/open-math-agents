# DVFEC0002: labeled-DAG unified direct enumeration certificate (draft)

`DVFEC0002` is a compressed successor to `DVFEC0001`.  It certifies no-omission for linear
big-line families of sizes 3/4/5 on 13 ambient vertices with cost at most 23, but it does **not**
store a canonical state table.  States are labeled mathematical objects reconstructed from a
topologically ordered transition DAG.  Canonicalization may be used by the external generator to
deduplicate states, but canonical correctness is not part of the kernel semantics.

## Mathematical objects

A line is a 13-bit vertex mask of size 3, 4, or 5.  Its cost is 2, 5, or 9 respectively.  A state
is a finite linear family of such lines with total cost at most 23.  Zero-degree vertices are
allowed.  States with at least 6 lines are terminal objects for the dense branch.

## State order and level boundaries

The certificate header stores state counts by line count `k=0..11`.  State indices are ordered by
nondecreasing `k`; state 0 is the empty root.  Within each level, states are ordered by first
discovery in the stream construction.  The terminal suffix begins with the first state of level 6.

No masks are stored in the state table.  The validator reconstructs each state exactly once, when
its definition edge is encountered.

## Candidate sequence

For a state of cost `C`, enumerate sizes `s=3,4,5` in increasing order.  For each size, enumerate
all `s`-subsets of the 13 vertices in lexicographic tuple order.  A candidate is present in the
implicit sequence only if `C+cost(s)<=23`.

A candidate is legal if its intersection with every existing line has size at most one.  The
recommended deletion filter is exact degree-sum tied-maximality.  For a nonempty parent, let `MS` be the maximum parent
endpoint-degree sum over existing lines and let `hit` indicate that the candidate intersects a
parent line attaining `MS`.  For the empty root, define `MS=0` and `hit=false`.  The candidate
passes when its child endpoint-degree sum is at least `MS+hit`.  No viability, leafless, support, or colorability test is used.

The kernel recomputes the number of passing candidates for each state and consumes exactly that
many edge records from the stream.  Therefore no per-state transition count needs to be stored.

## Edge records

The simplest byte-aligned record format is:

```
00                  definition edge, no payload
01 child:u32 perm:u64  reference edge
```

`perm` uses the low 52 bits as 13 nibbles `pi[0..12]`; the high 12 bits must be zero.

For a parent family `S` and candidate `t`:

* A definition record is valid only when the child is the next undefined state index.  It defines
  that child as `S union {t}` with no vertex permutation.  By first-discovery numbering this child
  index is implicit, so it is not stored.
* A reference record must point to an already-defined state in the next level.  It is valid when
  `{pi(m) | m in S} union {pi(t)}` equals the stored reconstruction of that child as a set.

A bit-packed production format can replace the leading byte by a packed one-bit record type.
Further compression is optional and does not change the semantics.

## Topological validation

While processing level `k`, definition records create states in level `k+1` in increasing index
order.  At the end of level `k`, exactly the states of level `k+1` must have been defined.  Thus
every state is defined before it is scanned, and the root-plus-edges induction proves that every
state is linear and cost-bounded without a separate state-table check.

Reference records may only refer to already-defined children.  This rules out cycles and multiple
inconsistent definitions.  Duplicate isomorphic states are mathematically harmless, although the
external generator normally deduplicates them.

## Completeness theorem

Let `H` be any linear cost-bounded family.  Induct on `|H|`.  The empty case is the root.  For
nonempty `H`, delete a line `e` attaining the maximum child endpoint-degree-sum signature.  By
induction the parent is isomorphic to a certificate state `p`.  Transporting `e` along that
isomorphism gives a candidate at `p` that is legal, cost-feasible, and maximum-or-tied.  The scan at
`p` therefore consumes a record for it, and the checked transition lands in a state isomorphic to
`H`.  No canonicalization theorem is required.

## Dense-branch scope and terminal alignment

The existing `DenseBiglineInput` interface additionally requires `6<=k<=11` and support at least
12.  Thus rows with `k<6` are not terminal objects for this branch; they are only induction
scaffold.  Low-support rows are likewise outside the original dense interface, but including them
in the enumeration is a harmless superset and avoids support-sensitive parent reasoning.  The
support-12/13 terminal census of 7,157,240 rows is therefore the exact required terminal scope,
not a missing slice of the larger 7,254,409 `k>=6` census.

Terminal coloring certificates use state indices.  Two alignments are acceptable: either certify
the whole contiguous `k>=6` superset, or store an eligibility bitset selecting exactly the
support-at-least-12 rows and compress the terminal stream in increasing state order.  The former
is simpler; the latter matches the existing interface exactly.

The state count 7,256,375 is an exactness/compression audit metric, not a soundness requirement:
duplicate isomorphic states only waste space and do not invalidate completeness.

## Compression rationale

For the complete cost-at-most-23 census there are 7,256,375 states.  Storing all masks explicitly
would require about 120 MB raw even at 13 bits per line.  In this DAG format, definition edges
carry almost no data.  Only reference edges beyond the first incoming edge need child/permutation
payloads.  This removes most of the storage and all runtime canonical-key comparison from the
kernel proof.


The highest remaining risk is the Lean streaming implementation: online reconstruction must be chunked/bitpacked to avoid proof-term memory explosion.
