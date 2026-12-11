# DVWM0004 weighted-primary candidate-major stream

Status: recommended kernel implementation mainline. The stream uses the exact weighted endpoint-degree primary key
`primary(u)=sum endpoint degrees+5|u|` with no qsec tiebreak. Weighted deletion completeness is already formalized by
`MaxDeletionWeighted.lean`, `WeightedGoodIso.lean`, `ReferenceEdgeTransport.lean`, and `DVFECCorrectness.lean`.

## Exact artifact

- stream: `/tmp/dvwm0004.bin`
- raw size: `55,535,299` bytes
- raw sha256: `ac37d9f40f13b290bb00bc934862f72f90b0c9e91c552acae34a8c43fc5ef3e5`
- packer: `pack_dvwm0004.cpp`
- independent validator: `validate_dvwm0004.cpp`
- replay result: `VALID states 7256376 edges 12666227 types 7256375,1604216,3805636 scanstates 1147086 candidates 398250710 legal 85550529`

## Format

Same byte-level format as `DVCM0006`, except magic is ASCII `DVWM0004`:

- 64-byte header: magic, `u32` state count, `u32` edge count, twelve `u32` level counts;
- type 0 definition: one byte, creates the implicit next state index;
- type 1 identity reference: one byte plus `u24` child;
- type 2 permutation reference: one byte plus `u24` child plus 52-bit packed permutation in seven little-endian bytes.

State ordering is first-discovery implicit-definition order. Every reference is backward. Emission order is candidate-major:
for each parent level `lev=0..10`, for candidate size `sz=3,4,5`, for fixed lexicographic candidate mask, scan all parents of that level in increasing state index.

## Exact scan semantics

For parent cost at most `23-cost(sz)`, reject illegal candidates when any existing line intersects the candidate in two or more vertices. Let `D` be the sum of parent endpoint degrees over the candidate endpoints. The inserted child's weighted primary is

```
candidate_primary = D + 6*sz
```

because each candidate endpoint degree increases by one and the inserted line also contributes weight `5*sz`.
Let `MS` be the maximum parent line primary. Let `hit` mean that some parent line of primary exactly `MS` intersects the candidate. Then the maximum existing-line primary in the child is exactly

```
MS + 1  if hit
MS      otherwise
```

A legal candidate is accepted exactly when `candidate_primary >=` that maximum. Equality is accepted. There is no qsec comparison.

## Counts

```
states                         7,256,376
definition edges               7,256,375
identity references            1,604,216
nonidentity references         3,805,636
total edges                   12,666,227
scanning states                1,147,086
cost-feasible scan lanes     398,250,710
legal candidate lanes         85,550,529
```

Cost-eligible scan-parent counts by level for sizes 3/4/5:

```
level    size3   size4   size5
0        1       1       1
1        3       3       3
2        12      12      10
3        54      40      26
4        256     201     87
5        1199    632     221
6        6177    3356    250
7        32367   9205    1419
8        72336   9768    0
9        552113  71311   0
10       482568  0       0
```

Thus total scan lane evaluations are the same as qsig: 328,066,596 triple, 67,588,235 quadruple, and 2,595,879 quintuple. The weighted primary filter changes only acceptance, not scan-domain size.

## Kernel consequence

Compared with qsig, the fixed-candidate bitplane scan omits all codegree arithmetic, squaring, qsec comparison, and qsec tie control. It needs only legality, cost, parent line primaries/max-primary, hit, a small endpoint-degree sum, addition, and comparison. A 16,384-lane prototype of this reduced arithmetic compiled in about 1.48s versus about 4.13s for a qsec32 qsig prototype in the same lane-count setting.
