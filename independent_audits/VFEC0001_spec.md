# VFEC0001: forward-viable enumeration certificate

`VFEC0001` certifies forward closure of pure-triple leafless partial states under all
legal, arithmetically viable extensions.  It does not use or certify canonical labeling.

All integers are little endian.

## Header

- 8 bytes: ASCII `VFEC0001`
- `u8 p`: number of support vertices
- `u8 K`: target number of triples
- `u32 state_count`
- `u32 transition_count`

## State records

Exactly `state_count` records follow.  A record is:

- `u8 k`: number of triples
- `k` × `u16` support bitmasks, sorted ascending

Each mask must have exactly three bits among bits `0..p-1`.  The order of masks is immaterial
mathematically; sorting is only for deterministic encoding.  States must be ordered by nondecreasing
`k`; index 0 must be the empty root state (`k=0`).

## Transition groups

One group follows for every state, in state-index order:

- `u16 count`
- for each transition:
  - `u16 child_index`
  - `ceil(p/2)` permutation bytes

The added triple is implicit.  For a parent state, enumerate all triples
`(a,b,c)` in lexicographic `itertools.combinations(range(p),3)` order, keep those that are
linearly legal and arithmetically viable, and align the transition records with that filtered
sequence in the same order.  `count` must equal the length of that sequence.  Terminal states
(`k=K`) have count zero.

A permutation is packed as `p` four-bit values, low nibble first in each byte.  If `pi` is the
permutation, byte `floor(i/2)` contains `pi[i]` in its low nibble for even `i` and high nibble
for odd `i`; unused trailing nibbles are zero.

## Legality and viability

A triple mask `tm` is linearly legal for state masks `S` iff

```
popcount(tm & u) <= 1   for every u in S.
```

Let `deg[x]` be the number of existing triples incident with support vertex `x`, and let
`nd` be the degrees after adding `tm`.  With `rem = K-(k+1)`, the extension is viable iff

```
2 - nd[x] <= rem                         for every x
sum_x max(0, 2 - nd[x]) <= 3 * rem.
```

These are necessary conditions for any completion to a leafless `K`-triple state: each future
triple covers a vertex at most once, and three support incidences per future triple are all
that is available.

## Transition validity

For parent masks `S`, added mask `tm`, child masks `C`, and permutation `pi`, the checker must
verify:

1. `pi` is a permutation of `0..p-1`;
2. the child exists and has `k+1` triples;
3. `{ pi(m) | m in S } union { pi(tm) } = C` as sets,
   where `pi` acts bitwise on support labels.  The child row itself is not permuted again.

Thus big-line labels are irrelevant; the witness is only a support-vertex isomorphism.

## Certified closure property

For every catalog state and every legal+viable triple extension, there is a valid transition
to a catalog child.  Since viability is necessary for completion and is preserved after deleting
any one big line from a completable object, induction on the number of big lines shows that the
iso class of every completable partial object occurs in the catalog.  Terminal validity additionally
requires every support vertex to have degree at least two.

Unreachable duplicate states would not affect soundness, though the current artifacts have none.
