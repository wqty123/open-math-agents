# DVFEC0004: first-discovery labeled-DAG enumeration certificate

Status: full external byte stream generated and independently replay-validated.  This is the
enumeration/no-omission certificate format; it does not include terminal coloring witnesses.

## Exact validated census

```
states incl empty root       7,256,376
edges / passing transitions 12,666,227
definition edges             7,256,375
identity references          1,489,182
nonidentity references       3,920,670
scanning states              1,147,086
candidate scans              398,250,710
legal candidates             85,550,529
```

Independent C++ stream replay result:

```
VALID states 7256376 edges 12666227 types 7256375,1489182,3920670
scanstates 1147086 candidates 398250710 legal 85550529
```

Raw stream `/tmp/dvfec0004.bin` is exactly 56,340,537 bytes.  Its sha256 is

```
4c563324ac658116f716426b59acf8c2d1b979d606e4fa0bae6585fa70e75a4b
```

xz -1 compressed size is exactly 18,249,476 bytes.

## Binary layout

All integers are little endian.

### Header: 64 bytes

```
offset  size  contents
0       8     ASCII magic "DVFC0004"
8       4     u32 num_states = 7,256,376
12      4     u32 num_edges  = 12,666,227
16      48    u32 level_count[12]
```

`level_count[k]` is the number of states with exactly `k` big lines, for `k=0..11`:

```
1, 3, 12, 60, 285, 1606, 8666, 52828, 263034, 552113, 3647787, 2729981
```

### Transition records

After the header there is exactly one record for every passing candidate transition, in stream
scan order.  Record types:

```
00                      definition edge, no payload
01 child:u24            identity reference edge
02 child:u24 perm:u56   nonidentity reference edge
```

The stream must end exactly after the last record.  `num_edges` is redundant audit metadata;
alignment is enforced by the scan itself plus exact end-of-stream validation.

## State ordering and implicit definitions

States are ordered by first discovery in the forward scan:

- state 0 is the empty root;
- states are generated level by level;
- within a level, parent states are scanned in their first-discovery order;
- the first time an iso class is reached, its representative is the exact labeled extension
  produced by that parent transition.

Consequently a definition edge implicitly defines the next unused state index.  No child payload is
stored for type `00`.  References always point backward to an already defined state index, although
they may point within the next level because all parents of level `k` are processed before level
`k+1` states are scanned.

The ordering is not required to coincide with the original genbg/catalog order.  A separate mapping
artifact gives stream position ↔ original catalog row index.

## Candidate scan order

For a state of cost `C`, candidate line sizes are scanned in order `3,4,5`, skipping a size when
`C+cost(size)>23`, where

```
cost(3)=2, cost(4)=5, cost(5)=9.
```

Within each size, endpoint tuples are enumerated in increasing lexicographic order
`(v1<...<vs)`, equivalently recursive ascending combinations.  This is not integer-mask order.

## Weighted endpoint-degree filter

For a parent family `W`, let

```
deg(v)   = number of parent lines containing v
sig(x)   = sum_{v in x} deg(v) + 5*|x|
MS       = maximum sig(x) over existing parent lines, or no maximum for the empty root
hit      = whether the candidate intersects at least one existing parent line whose sig is MS
```

A candidate `t` is scanned only if it is linearly compatible with `W` (intersection at most one
vertex with every existing line) and the cost budget remains at most 23.  In the child, endpoint
degrees of `t` are incremented before computing its signature.  The filter accepts exactly when:

- parent is empty: every legal budgeted candidate passes;
- otherwise `sig_child(t) >= MS + (hit ? 1 : 0)`.

This is the weighted degree-sum rule `sumdeg+5*size`, covered by kernel's
`MaxDeletionWeighted.lean` with weight proportional to line size.

## Record semantics

Let `W` be the current parent representative and `t` the current candidate.  Let `ext` be the
labeled family `W ∪ {t}`.  Line order inside representatives is irrelevant mathematically, but for
deterministic replay representatives are stored internally as sorted integer masks.

- Type `00` definition: the child index is implicit (`next_state_index`).  The child representative
  is exactly `ext`, with identity permutation.
- Type `01` identity reference: `ext` must already equal the stored child representative exactly as
  a labeled line set.
- Type `02` nonidentity reference: applying `perm` to the vertices of `ext` must yield exactly the
  stored child representative as a labeled line set.  Equivalently, in exact orientation,
  `states[child] = img perm ext`.  This is the orientation used by
  `hstep_of_forward_reference_edges`; the inverse orientation is only an equivalent abstraction.

`perm` uses the low 52 bits as thirteen 4-bit fields: bits `4x..4x+3` are the image of vertex `x`.
Only the low 52 bits are stored; the upper bits are implicitly zero.  A validator must check that the 13 images are
a permutation of `0..12` (the check can be shared/cached when dictionary compression is later used,
but no dictionary is part of DVFEC0004).

## Correctness interpretation

Canonicalization is not part of kernel semantics.  It was used externally only to deduplicate iso
classes and choose first-discovery representatives.  Soundness of the stream depends only on the
record semantics above.  Census exactness is an audit/compression check, not a logical soundness
premise: duplicate states would only waste space, while missing transition witnesses are prevented
by exact scan alignment.

The max-deletion completeness theorem is separate.  Kernel already has a compiling clean-axiom
formalization for the weighted `sumdeg+weight(size)` rule used here.  The stream
provides the concrete `hstep` evidence needed by that theorem.

## Terminal ordinal mapping

Terminal rows for `DenseBiglineInput` are the states with `6≤k≤11` and support at least 12, ordered
by increasing DVFEC stream position.  There are exactly 7,157,240 such rows.

The terminal coloring certificate must be D13G0004, which was generated directly on these exact
first-discovery labeled representatives.  Earlier catalog-representative reindexing experiments are
not semantically aligned with the stream and must not be used as kernel input.  D13G0004 validates
all 7,157,240 rows with 4 explicit fallback rows.  See `D13G0004_spec.md`.

## Current limitations

- The 56 MiB raw stream is an external audit artifact, not yet a kernel-scale embedded artifact.
  Bit-packing types, shortening child indices, chunking and/or permutation compression remain
  necessary engineering steps.
- Type bytes are byte-aligned for audit simplicity.  No bitplane or entropy encoding is part of
  this version.
- The validator currently recomputes the candidate filter scalar-wise.  This proves semantics but
  is not the intended kernel implementation complexity.
