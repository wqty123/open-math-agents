# VFEC0002: max-signature forward-viable enumeration certificate

`VFEC0002` certifies forward closure of pure-triple leafless partial states under legal,
arithmetically viable extensions whose newly added triple has maximal invariant signature.
Unlike VFEC0001 it stores only max-signature transitions.  Canonical labeling is not part of
the certified semantics.

All integers are little endian.

## Header

- 8 bytes ASCII `VFEC0002`
- `u8 p`: number of support vertices
- `u8 K`: target number of triples
- `u32 state_count`
- `u32 transition_count`

## State records

Exactly `state_count` records follow:

- `u8 k`
- `k` × `u16` support bitmasks, sorted ascending

Each mask must have exactly three bits among `0..p-1`.  States must be ordered by
nondecreasing `k`; index 0 must be the empty root.

## Transition groups

One group follows for every state in state-index order:

- `u16 count`
- for each transition:
  - `u32 child_index`
  - `ceil(p/2)` permutation bytes

The added triple is implicit.  For each parent state, enumerate all triples in lexicographic
`combinations(range(p),3)` order, keep those that are legal, viable, and max-signature, and
align transition records with that filtered sequence.  Terminal states have count zero.

A permutation is packed as in VFEC0001: `p` four-bit values, low nibble first.

## Legality and viability

A triple mask `tm` is legal for masks `S` iff `popcount(tm & u)<=1` for every `u` in `S`.

Let `deg` be support incidence degrees before the extension and `nd` after adding `tm`.
With `rem=K-(k+1)`, viability is

```
nd[x] + rem >= 2                       for every x
sum_x max(0, 2 - nd[x]) <= 3 * rem.
```

These are necessary conditions for completion to a leafless `K`-triple state.

## Second-order invariant signature

For a triple system `E` on support vertices `V`:

1. `deg(x)` is the number of triples incident with `x`.
2. For a vertex `x` and incident triple `e`, let `otherPair(x,e)` be the two-element multiset
   of degrees of the other endpoints of `e`, sorted descending.
3. The vertex signature of `x` is the ordered pair
   `(deg(x), D(x))`, where `D(x)` is the multiset of all `otherPair(x,e)` over incident
   triples `e`, sorted descending lexicographically.
4. The triple signature of `e` is the multiset of the vertex signatures of its three
   endpoints, sorted descending lexicographically.

Signatures are compared lexicographically in their nested tuple representation.  The precise
choice of linear order is mathematically arbitrary, but a verifier must use the same order
when recomputing maximality.  Equality is a tie and all tied maxima are allowed: the new
triple passes iff its signature equals the greatest signature in the extended system.

This signature depends only on the incidence relation, so it is invariant under support
permutation.  In the completeness induction, delete a maximal-signature triple from a
completable object.  The parent is still completable and viable, and the reverse extension is
exactly a legal+viable+max-signature transition.

## Transition validity

For parent masks `S`, added mask `tm`, child masks `C`, and permutation `pi`, verify:

1. `pi` is a permutation of `0..p-1`;
2. the child exists and has `k+1` triples;
3. `{ pi(m) | m in S } union { pi(tm) } = C` as sets.

Terminal states must have no outgoing transitions and every support vertex must have degree
at least two.
