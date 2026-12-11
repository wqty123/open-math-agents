# DVFEC0003: first-discovery labeled-DAG enumeration certificate

Status: full external byte stream generated and independently replay-validated.  This is the
enumeration/no-omission certificate format; it does not include terminal coloring witnesses.

## Exact validated census

```
states incl empty root       7,256,376
edges / passing transitions 15,214,695
definition edges             7,256,375
identity references          2,621,476
nonidentity references       5,336,844
scanning states              1,147,086
candidate scans              398,250,710
legal candidates             85,550,529
```

Independent C++ stream replay result:

```
VALID states 7256376 edges 15214695 types 7256375,2621476,5336844
scanstates 1147086 candidates 398250710 legal 85550529
```

Raw stream `/tmp/dvfec0003.bin` is exactly 89,742,791 bytes.  Its sha256 is

```
fb69c74611d7567b826c28d703eab456fe23ee36820b70b78e625f6c3e4eb6aa
```

xz -1 compressed size is 28,406,848 bytes.

## Binary layout

All integers are little endian.

### Header: 64 bytes

```
offset  size  contents
0       8     ASCII magic "DVFC0003"
8       4     u32 num_states = 7,256,376
12      4     u32 num_edges  = 15,214,695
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
01 child:u32            identity reference edge
02 child:u32 perm:u64   nonidentity reference edge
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

## Plain endpoint-degree filter

For a parent family `W`, let

```
deg(v)   = number of parent lines containing v
sig(x)   = sum_{v in x} deg(v)
MS       = maximum sig(x) over existing parent lines, or no maximum for the empty root
hit      = whether the candidate intersects at least one existing parent line whose sig is MS
```

A candidate `t` is scanned only if it is linearly compatible with `W` (intersection at most one
vertex with every existing line) and the cost budget remains at most 23.  In the child, endpoint
degrees of `t` are incremented before computing its signature.  The filter accepts exactly when:

- parent is empty: every legal budgeted candidate passes;
- otherwise `sig_child(t) >= MS + (hit ? 1 : 0)`.

This is the plain degree-sum rule formalized in kernel's `MaxDeletionDegree.lean`.  The weighted
size variant is mathematically available but is not the format used in DVFEC0003.

## Record semantics

Let `W` be the current parent representative and `t` the current candidate.  Let `ext` be the
labeled family `W ∪ {t}`.  Line order inside representatives is irrelevant mathematically, but for
deterministic replay representatives are stored internally as sorted integer masks.

- Type `00` definition: the child index is implicit (`next_state_index`).  The child representative
  is exactly `ext`, with identity permutation.
- Type `01` identity reference: `ext` must already equal the stored child representative exactly as
  a labeled line set.
- Type `02` nonidentity reference: applying `perm` to the vertices of `ext` must yield exactly the
  stored child representative as a labeled line set.

`perm` uses the low 52 bits as thirteen 4-bit fields: bits `4x..4x+3` are the image of vertex `x`.
The upper 12 bits are zero in the current generator.  A validator must check that the 13 images are
a permutation of `0..12` (the check can be shared/cached when dictionary compression is later used,
but no dictionary is part of DVFEC0003).

## Correctness interpretation

Canonicalization is not part of kernel semantics.  It was used externally only to deduplicate iso
classes and choose first-discovery representatives.  Soundness of the stream depends only on the
record semantics above.  Census exactness is an audit/compression check, not a logical soundness
premise: duplicate states would only waste space, while missing transition witnesses are prevented
by exact scan alignment.

The max-deletion completeness theorem is separate.  Kernel already has a compiling clean-axiom
formalization for plain degree-sum and for the more general `sumdeg+weight(size)` rule.  The stream
provides the concrete `hstep` evidence needed by that theorem.

## Terminal ordinal mapping

Terminal rows for `DenseBiglineInput` are the states with `6≤k≤11` and support at least 12, ordered
by increasing DVFEC stream position.  There are exactly 7,157,240 such rows.

The original catalog-order D13G0002 certificate has already been reindexed.  In DVFEC order the
sole fallback row is terminal ordinal 51,500 (global catalog row 62,891).  The reindexed files are
`d13g64_target_codes6_dvfec.bin` and `d13g64_fallback_dvfec.bin`; their independent validator
prints `rows 7157240 valid 7157240 invalid 0 fallback_valid 1`.

## Current limitations

- The 86 MiB raw stream is an external audit artifact, not yet a kernel-scale embedded artifact.
  Bit-packing types, shortening child indices, chunking and/or permutation compression remain
  necessary engineering steps.
- Type bytes are byte-aligned for audit simplicity.  No bitplane or entropy encoding is part of
  this version.
- The validator currently recomputes the candidate filter scalar-wise.  This proves semantics but
  is not the intended kernel implementation complexity.
