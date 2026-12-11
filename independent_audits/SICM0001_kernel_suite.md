# SICM0001 size/intersection candidate-major kernel artifact suite

Status: generated and independently replay-validated.  This is the proposed first kernel mainline, replacing the weighted-primary lane.

## Mathematical filter

For a line `L` in a family `F`, the exact invariant key is

```text
sikey(F,L) = lexicographic ( |L|, #{ M in F\{L} : M intersects L } )
```

A scanned candidate is accepted exactly when it is lexicographically maximal in the inserted child family.  Lines smaller than the current maximum line size can never pass and are not scan lanes.  Larger lines pass the invariant part automatically but still require legality and cost feasibility.  Equal-size lines use intersection-count comparison.

For equal-size scanning, let `mb` be the maximum parent intersection count among parent lines of that size, `cc` the number of parent lines intersecting the candidate, and `hit` mean that the candidate intersects at least one tied line whose parent count is `mb`.  The exact pass predicate is

```text
cc > mb  OR  (cc = mb AND NOT hit)
```

This is exact, not a relaxation.  If `hit` holds, a tied maximum line increments to `mb+1`, so `cc>mb` is necessary.  If `hit` does not hold, every below-maximum line increments to at most `mb` and no tied maximum line increments, so `cc>=mb` suffices.

The Lean mathematical chain is in:

- `SIExactKey.lean` — concrete invariant, permutation invariance, exact-child reach theorem
- `SICorrectness.lean` — explicit-reference transport and `si_dvfec_reach`
- `SIFinalReduction.lean` — conditional finite dense-H4 reduction

All three compile with only `[propext, Classical.choice, Quot.sound]`.

## SICM0001 transition stream

File: `sicm0001.bin.xz`

```text
raw size              55,525,900 bytes
raw sha256            436cc4acb09df5322713f9c3b2b495b91274cceaa26b861fb44538fe1f9436e8
xz sha256             5ec37b775a73abd7c974230fca52ea607b528a655e691e36722726dfe46785ac
states                7,256,376 including root
edges                 12,664,768
definition edges      7,256,375
identity references   1,603,266
permutation refs      3,805,127
scan lane domain      231,703,329
legal scan lanes      45,108,155
```

Level counts are exactly

```text
1, 3, 12, 60, 285, 1606, 8666, 52828, 263034, 552113, 3647787, 2729981
```

Important: `SICM0001` is not a byte permutation of the original parent-major `DVFECSI01` stream.  It is a regenerated candidate-major first-discovery stream using the same exact SI predicate.  Its transition multiset cardinality and reachable-state level counts agree exactly with independently replayed `DVFECSI01`; terminal and lane artifacts in this suite are aligned to `SICM0001`.

### Binary format

Header:

```text
0   8 bytes ASCII "SICM0001"
8   u32le state count
12  u32le edge count
16  twelve u32le level counts
64  first edge record
```

Records occur in candidate-major scan order:

```text
level 0..10, then size 3..5, then lexicographic candidate mask,
then parent states in first-discovery order
```

Only accepted scan lanes emit records:

```text
type 0: 1 byte total       definition edge
type 1: 1+3 bytes total    identity reference, child as u24le
type 2: 1+3+7 bytes total  nonidentity reference, child u24le then permutation u56le
```

For type 2 the low 52 bits of the permutation word are thirteen 4-bit image values.  Type 1 is exactly the identity permutation and stores no permutation bytes.

## Batch and scan-chunk indexes

Files:

```text
sicm0001_batch_index.csv
sha256 05c9f90d98f28075d0a080fbdf603fc1721dfad5fbd4f9de30d882c173d5b752
rows 25,168

sicm0001_scanchunk_index.csv
sha256 261ab94bfdf536a08424971e6719be18c5af07483e0fc12ef1115806b4142b03
rows/chunks 74,503
```

Batch columns:

```text
lev,sz,cidx,mask,scan_start,active,edge_start,accepted,def_start,defs,ref_start,refs,perm_start,perms
```

Here `active` counts SI-relevant cost-active scan lanes only: candidates with infeasible cost or size below the parent's maximum size occupy no lane.  Prefix totals:

```text
scan lanes       231,703,329
accepted edges   12,664,768
definitions       7,256,375
references        5,408,393
nonidentity refs  3,805,127
```

Scan-chunk columns:

```text
gchunk,batch_row,lev,sz,cidx,mask,chunk_in_batch,scan_start,lanes,edge_start,edges
```

`lanes` is the actual lane count in a final partial chunk, not padded capacity.  Scan positions are split by their high bits: low 12 bits are the within-4096 position and high bits select `chunk_in_batch`.

## Edge/scan-position table and lanes

Raw position table:

```text
sicm0001_edgepos.bin
sha256 78190b853f7da1db2fc2b204f21e15fde898c850aae00bace1e8b244a82bb189
entries 12,664,768 u32le values after a 24-byte DVEP header
maximum position 482,567
strictly-increasing/in-range errors per batch: 0
```

The value for edge ordinal `q` is its zero-based SI-relevant scan-lane offset within its candidate batch.

File: `silp0001_poslanes.bin.xz`

```text
raw size       31,662,168 bytes
raw sha256     9278a96a54822270e86da347fa8ffa62282daacaae3bc1f926decc3738844f1b
xz sha256      1a6a1633c9dfbd5f5a69318d5b57773489e81083f471018cd9665749efe63c64
magic          SILP0001
width          12,664,832 padded edge-order lanes
chunks         3,092
planes/chunk   20 contiguous 512-byte bitplanes
```

Inverse bitplane decoding reconstructs every position exactly (`errors 0`).

## Chunked transition lanes SILC0001

File: `silc0001_chunks.bin.xz`

```text
raw size       43,456,088 bytes
raw sha256     6f609c2c18792b83e25b6ffe6e829b4dc90cd0227247175692fd05b9f0039f37
xz sha256      0383f4a0f054c1305e929b57dd4787923d55bd584dc9c9d677c55467d130e041
```

Widths:

```text
edge lanes       12,664,832 (3,092 chunks)
child lanes       5,410,816 (1,321 chunks)
permutation lanes 3,805,184 (929 chunks)
```

For each 4096-edge chunk there are two contiguous 512-byte type planes.  Type coding is `00` definition, `01` identity reference, `10` nonidentity permutation reference.  Reference chunks contain 23 contiguous child-index planes.  Permutation chunks contain 52 contiguous permutation-bit planes.  Inverse transformation reconstructs plane-major `SILM0001` exactly.

## SI-aligned cyclic terminal certificate

Target rows were extracted when each definition edge first created a dense state (`level>=6`, support at least 12), in `SICM0001` discovery order:

```text
target rows 7,157,240
sha256       81f8cf938434b6634ce161a232113b8c78834463eed4d213c01170f175bacc24
```

Cyclic entries:

```text
entries sha256 0bc39a61f98819c0596ab62bb0813f6d551571c7792350f0a4e7ede125a82a18
```

File: `d13mp002_sicm_cyclic.bin.xz`

```text
raw size       7,175,470 bytes
raw sha256     046cceb359c44b8da9c6634a9306090238bc82b4fafe47264306d2740943e8f7
xz sha256      84550ca5b60c418079a50e2415ad26672827a1b2701fd4083d1e2cc5a4aadec7
validation     VALID rows 7157240 valid 7157240 greedyfail 0
```

`D13MP002` is the variable-width permutation-index format.  A fixed-stride `D13MP003` copy also validates with the same row counts; raw sha256:

```text
2b60bc3f61fb3ab32ee51517394ba70c54e0dd925487c35aa8537f994ae83e23
```

The input-order first-fit cyclic color oracle succeeds for every row; there are no hard CP fallback cases.
