# DVCM0006 qsig candidate-major prototype

Status: implementation prototype, not the primary semantic anchor. The primary frozen certificate remains parent-major `DVFC0006`; this stream has exactly the same states, edges, filters, and correctness interface but emits edges in candidate-major order to support bit-sliced kernel control flow.

## Exact files

- stream `/tmp/dvfec_qscm0006.bin`
- raw size `28,397,992`
- raw sha256 `5fd5b68eb318d5279b9a18045bb436f7280a7f02fbf9c5f4271fa33bfe83543c`
- independent validator `/tmp/validate_dvfec_qscm.cpp`
- replay result `VALID states 7256376 edges 9255517 types 7256375,121287,1877855 scanstates 1147086 candidates 398250710 legal 85550529`

## Format

Same header and edge record encoding as `DVFC0006`, except magic is ASCII `DVCM0006`:

- type 0: definition, one byte, implicit next state;
- type 1: identity reference, `u24` child;
- type 2: permutation reference, `u24` child plus 52-bit packed permutation in 7 little-endian bytes.

State ordering is still first-discovery implicit-definition order, and all references are backward. Level counts are unchanged.

## Scan/emission order

For each parent level `lev=0..10`:

1. collect already discovered states of that exact level in increasing state index;
2. for each candidate size `sz=3,4,5`;
3. for each candidate mask in the fixed lexicographic combination order;
4. scan parents in increasing state index, skipping the candidate only when `parentcost+cost(sz)>23`;
5. emit one record for every legal candidate accepted by the exact qsig filter.

Thus the primary batching dimension is `(lev,sz,candidate mask)`. Within one batch, all parent scans use the same candidate mask, which is the intended bit-sliced kernel control flow.

## Mathematical filter

The weighted primary hitmax expression is exact for qsig primary because the weight is `5|u|`:

```
candidate_primary = parent_endpoint_degree_sum(candidate) + 6*sz
maximum_existing_primary = parent_max_primary + (candidate intersects any parent-max line ? 1 : 0)
```

Only candidates passing this exact primary comparison need the qsec tiebreak. The qsec tiebreak uses the formally proved parent-side increments in `QSIGIncremental.lean`.

## Exact scan histogram

The following histogram was recomputed independently from the candidate-major stream. `cand` counts cost-feasible candidate/parent pairs actually considered, `legal` counts those passing size/linearity legality, and `accept` counts emitted edges. Rows with zero candidates are omitted.

Scanning states by parent level:

```
0:1 1:3 2:12 3:54 4:256 5:1199 6:6177 7:32367 8:72336 9:552113 10:482568 11:0
```

Scanning states by parent cost:

```
0:1 2:1 4:2 5:1 6:5 7:2 8:16 9:8 10:56 11:33 12:257 13:174 14:1461 15:1068 16:10040 17:7962 18:73442 19:63602 20:501024 21:487931
```

Per `(level,candidate-size)` batches:

```
LS 0,3 cand 286 legal 286 accept 286
LS 0,4 cand 715 legal 715 accept 715
LS 0,5 cand 1287 legal 1287 accept 1287
LS 1,3 cand 858 legal 679 accept 255
LS 1,4 cand 2145 legal 1382 accept 1032
LS 1,5 cand 3861 legal 1918 accept 1918
LS 2,3 cand 3432 legal 2055 accept 284
LS 2,4 cand 8580 legal 3227 accept 1862
LS 2,5 cand 12870 legal 3172 accept 3085
LS 3,3 cand 15444 legal 7373 accept 416
LS 3,4 cand 28600 legal 8059 accept 4158
LS 3,5 cand 33462 legal 5607 accept 5343
LS 4,3 cand 73216 legal 30041 accept 771
LS 4,4 cand 143715 legal 27659 accept 12086
LS 4,5 cand 111969 legal 11936 accept 11936
LS 5,3 cand 342914 legal 126415 accept 1662
LS 5,4 cand 451880 legal 78105 accept 36574
LS 5,5 cand 284427 legal 23862 accept 23862
LS 6,3 cand 1766622 legal 578943 accept 4756
LS 6,4 cand 2399540 legal 309315 accept 158779
LS 6,5 cand 321750 legal 24075 accept 24075
LS 7,3 cand 9256962 legal 2735306 accept 19226
LS 7,4 cand 6581575 legal 767900 accept 473501
LS 7,5 cand 1826253 legal 78202 accept 78202
LS 8,3 cand 20688096 legal 5966924 accept 101173
LS 8,4 cand 6984120 legal 772776 accept 772563
LS 9,3 cand 157904318 legal 37846688 accept 574744
LS 9,4 cand 50987365 legal 3920465 accept 3919511
LS 10,3 cand 138014448 legal 32216157 accept 3021455
```

This distribution is important for kernel batching: levels 9 and 10 dominate candidate scans, while level-9 quadruples have an unusually high acceptance ratio.

## Exact arithmetic bounds and tertiary-key negative result

Independent full-scan maxima over all scanning states and all legal candidates:

```
parent vertex degree      max 6     3 bits
parent vertex codegree    max 27    5 bits
parent line primary       max 37    6 bits
parent max primary        max 37    6 bits
candidate endpoint sum D  max 10    4 bits
updated codegree          max 29    5 bits
hit increment aa          max 5     3 bits
line qsec                 max 2555  12 bits
parent cost               max 23    5 bits
```

These are observed exact maxima on the full frozen stream's scan space, not merely loose mathematical bounds. They are sufficient for choosing fixed-width bitplane lanes if the implementation reproduces the same scan domain.

A tertiary lexicographic key using `sum(codeg^3)` was also evaluated as a possible compression improvement. Among 5,641,033 primary-tied candidates, 1,646,476 passed strictly on qsec and 583,847 exactly tied qsec; the cube tiebreak would reject only 734 additional candidates. Thus stronger arithmetic tiebreaks are not worth their extra kernel complexity: qsig is already near its practical compression limit, and even perfect resolution of every qsec tie could remove at most 583,847 of 9,255,517 edges.

## Filter selectivity by batch

Full-scan filter selectivity (`strict` = accepted inside a primary tie by strict qsec, `sectie` = accepted with exact qsec tie; candidates with strict primary inequality are not in `primtie`):

```
LS 9,3  legal 37,846,688 primtie 816,421 strict 225,483 sectie 96,695 accept 574,744
LS 9,4  legal 3,920,465  primtie 910     strict 0       sectie 0      accept 3,919,511
LS 10,3 legal 32,216,157 primtie 4,398,335 strict 1,267,792 sectie 431,265 accept 3,021,455
```

Notably, all legal size-5 candidates are accepted in every batch, and high-level size-4 candidates are almost all strict-primary acceptances with negligible qsec use. The qsec-heavy control flow is concentrated in triple insertion at levels 9–10, especially level 10.

## Reference permutation structure

Exact candidate-major nonidentity-reference permutation statistics:

```
distinct nonidentity permutations: 84,777
singleton permutations:             55,672 distinct used once
edge-weighted moved-point profile:
  2 moved:  903,239 references
  3 moved:   65,193
  4 moved:  250,890
  5 moved:   14,728
  6 moved:  166,824
  7 moved:   13,290
  8 moved:  172,785
  9 moved:   22,733
 10 moved:  142,720
 11 moved:   32,298
 12 moved:   67,438
 13 moved:   25,717
```

Thus 903,239 of 1,877,855 nonidentity references (about 48.1%) are mere transpositions. The top three permutations are single adjacent transpositions `(11 12)`, `(9 10)`, and `(7 8)` with frequencies 233,052, 217,460, and 200,916. This may justify a future specialized transposition-reference type, but it is not required for correctness and should not complicate the first kernel implementation.

## Rigorous fixed-width headroom

The scan-specific observed maxima above are much smaller, but simple mathematical bounds already justify 16-bit qsec arithmetic on every valid scan lane:

1. `deg(x)≤6`: lines through `x` have at least two other endpoints, and linearity makes all those incident neighbor occurrences distinct among only 12 other vertices.
2. `∑_x deg(x)=∑_{u∈W}|u|≤34`, since `2|u|≤3cost(u)` for sizes 3/4/5 and total cost is at most 23.
3. Hence `codeg(x)≤34`: linearity means each other vertex contributes its degree at most once to `codeg(x)`.
4. For a size-5-or-smaller candidate, `D≤5*6=30`; any updated codegree is at most `34+30+4=68`.
5. Therefore any line qsec is at most `5*68²=23120 < 2^15`, and primary keys are at most `5*6+25=55 < 2^6`.

These loose bounds are proof-oriented rather than tuned; they show that 16-bit unsigned arithmetic lanes have rigorous headroom even before using the sharper observed maxima.

## Cost-eligible scan-parent counts

For each level, the exact numbers of parents eligible for size 3/4/5 candidates (cost thresholds 21/18/14) are:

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

Thus level10 is triple-only and size5 disappears after level7. With candidate multiplicities `C(13,3)=286`, `C(13,4)=715`, `C(13,5)=1287`, total scan lane evaluations are exactly 398,250,710: 328,066,596 triple, 67,588,235 quadruple, and 2,595,879 quintuple. Padding each `(level,size,candidate)` batch independently to 4096 lanes gives about 114,543 batches with average occupancy about 85%.

## Type2 references by parent level

```
parent level  type2 references
0             2,285
1             3,193
2             5,171
3             9,632
4             23,187
5             53,432
6             134,747
7             307,648
8             319,747
9             829,809
10            189,004
```
