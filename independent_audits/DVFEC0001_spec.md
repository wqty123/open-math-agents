# DVFEC0001: unified direct forward enumeration certificate (draft)

`DVFEC0001` is a proposed proof-oriented certificate for all canonical partial big-line
families on 13 ambient vertices.  It avoids leafless viability, leaf stripping, and insertion
lifting.  A state is a linear family of big lines of sizes 3, 4, or 5 with cost at most 23,
where `cost(3)=2`, `cost(4)=5`, and `cost(5)=9`.  Pair lines are not stored: every uncovered
pair is understood to be available as a size-2 line in the completed linear space.

## State table

States are sorted by nondecreasing line count `k`, then by a deterministic canonical ordering.
State 0 is the empty family.  Each state record is:

```
k:u8
masks:k x u16, sorted increasingly
```

Every mask is a 13-bit vertex mask of size 3, 4, or 5.  The validator checks linearity
(pairwise intersections at most one vertex), cost at most 23, uniqueness, and ordering.
Zero-degree ambient vertices are allowed; support is exact but not constrained.

States with `k>=6` are terminal objects for the original dense branch.  Since states are sorted
by `k`, these form a contiguous suffix.  Terminal coloring certificates can use the same state
indices, avoiding a second canonical join.

## Candidate sequence

For a state of cost `C`, the candidate sequence is the concatenation, for sizes `s=3,4,5`
in increasing order, of all `s`-subsets of the 13 vertices in lexicographic tuple order.
A candidate of size `s` is considered only when `C+cost(s)<=23`; candidates beyond the cost
budget are omitted from the implicit sequence.

## Deletion filter

The recommended deletion signature is the child endpoint-degree sum.  For a line `e`, define

```
sig(e) = sum_{x in e} deg_child(x).
```

Let `MS` be the maximum parent signature before adding candidate `t`.  Because intersecting
lines in a linear system share at most one vertex, adding `t` increases the signature of an
existing line by exactly one when they intersect and leaves it unchanged otherwise.  Let `hit`
mean that `t` intersects at least one parent line whose parent signature is `MS`.  The filtered
transition condition is

```
sig_child(t) >= MS + (1 if hit else 0).
```

This is exact tied-maximality for the degree-sum signature.  A coarser implementation may omit
`hit`, but then it must treat the resulting larger set as the filtered sequence.

No leafless or deficit viability test is used.

## Transition records

For every state, the certificate stores `cnt:u16`, followed by one record per filtered
candidate, in the same order as the implicit candidate sequence:

```
child_index:u32
permutation:13 x 4 bits, packed low nibble first
```

For parent masks `S`, candidate mask `t`, permutation `pi`, and child masks `C`, the validator
checks

```
{ pi(m) | m in S } union { pi(t) } = C
```

as sets.  The child must have line count `k+1`.  Every nonroot state must receive at least one
incoming transition.  Since the empty root is present and every filtered legal extension is
aligned, induction on line count proves iso-completeness: delete a tied-maximum-signature line
from any linear cost-bounded family, apply the induction hypothesis to the parent, and reverse
the corresponding filtered extension.

## Terminal alignment

The enumeration certificate may be followed by a separately compressed terminal-coloring
bitstream.  Row `i` of that stream refers to enumeration state `i`, or optionally to the
contiguous suffix of states with `k>=6`.  The exact terminal stream format is independent and
can be either greedy replay codes or explicit assignments/fallbacks.
