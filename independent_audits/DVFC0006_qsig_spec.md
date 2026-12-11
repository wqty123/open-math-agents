# DVFC0006: qsig exact-child-max dense enumeration stream

Status: independently generated and replay-validated. This is the current preferred enumeration-certificate prototype.

## Exact counts

- states including empty root: `7,256,376`
- nonroot states / definition edges: `7,256,375`
- transition records: `9,255,517`
- type counts:
  - `D`: `7,256,375`
  - `R-id`: `123,199`
  - `R-perm`: `1,875,943`
- scan states: `1,147,086`
- candidate tests: `398,250,710`
- legal candidates before qsig filter: `85,550,529`
- raw stream: `28,384,608` bytes
- raw sha256: `a9ea863eed1853df9ccce8247d54023889dd6490a3c5aba852a42933d75d0305`
- `xz -1`: about `5.10 MB`
- independent validator result: `VALID`, wall time about `5.5 s` on this VM

Level counts, including root:

```
1, 3, 12, 60, 285, 1606, 8666, 52828, 263034, 552113, 3647787, 2729981
```

## Header: 64 bytes

All integers are little endian.

| offset | size | meaning |
|---:|---:|---|
| 0 | 8 | ASCII `DVFC0006` |
| 8 | 4 | `num_states = 7,256,376` |
| 12 | 4 | `num_edges = 9,255,517` |
| 16 | 48 | `u32 level_counts[12]` for line-count levels 0–11 |

## Edge records

Records begin at byte 64 and are consumed in scan order. There is no per-record parent or candidate: the validator deterministically replays the scan and consumes one record exactly when a candidate passes the semantic filter below.

- type `0`, `D`, length 1 byte: definition edge. Its child is implicitly the next never-defined state index in first-discovery order.
- type `1`, `R-id`, length 4 bytes: reference edge using the identity permutation. Bytes 1–3 are the child state index as `u24` little endian.
- type `2`, `R-perm`, length 11 bytes: reference edge using an explicit permutation. Bytes 1–3 are child index as `u24`; bytes 4–10 pack the permutation in 13 nibbles. Nibble `x` is the image of vertex `x`; the low 52 bits are used and the high 4 bits must be zero.

Every reference child index must be strictly backward in first-discovery order (equivalently, already defined at consumption time). Level must equal parent level + 1.

## State representation and ordering

State 0 is the empty labeled family. States are ordered by first definition in the scan. Each nonroot state stores up to 11 sorted 13-bit line masks. The definition-edge representative is the sorted insertion of the parent representative masks plus the current candidate mask.

For a reference edge, let `F` be that same labeled sorted insertion. If the packed permutation is `π`, the validator maps every vertex `x` in every line of `F` to `π(x)`, sorts each resulting line mask and the line list, and requires exact equality with the referenced child representative. The identity type is exactly this check with `π=id`, with the permutation payload omitted.

## Deterministic candidate scan order

For parent state indices in increasing order:

1. skip the parent if `cost(parent)+2>23`;
2. scan line sizes `3,4,5` in that order;
3. skip a size if `cost(parent)+cost(size)>23`;
4. scan size-`s` vertex subsets in lexicographic tuple order `(x1<...<xs)`;
5. reject a candidate if any internal pair is already covered, equivalently if it intersects an existing big line in at least two vertices;
6. apply the exact qsig child-tied-max filter below;
7. consume exactly one edge record for each surviving candidate.

Costs are `cost(3)=2`, `cost(4)=5`, `cost(5)=9`.

## Exact qsig filter

Let the child family be `C = parent ∪ {B}` and let `deg(x)` be the number of big lines of `C` containing vertex `x`.

For a line `u` in `C`:

```
primary(u) = sum_{x in u} deg(x) + 5 |u|
codeg(x)  = sum_{lines v containing x} sum_{y in v, y != x} deg(y)
qsec(u)   = sum_{x in u} codeg(x)^2
```

Let `maxprimary` be the maximum primary among parent lines (empty parent uses zero), and let `maxsec` be the maximum qsec among parent lines attaining `maxprimary`. The candidate `B` is accepted exactly when:

```
primary(B) > maxprimary
  OR
(primary(B) = maxprimary AND qsec(B) >= maxsec)
```

This is exact child-tied-max filtering for the lexicographic key `(primary,qsec)`. It is not a parent-side hit approximation. Parent-side incremental arithmetic may be used as an implementation shortcut only if it is proved equivalent.

## Correctness interface

The required enumeration step theorem is:

```
if state i is a permutation image of W, and B passes the exact qsig filter for W,
then the consumed edge gives a state j and permutation π such that
state j is the π-image of insert B W.
```

The exact-child-tied-max deletion completeness theorem applies because `(primary,qsec)` is vertex-permutation invariant. Lean components already compiled with standard axioms only:

- `InvariantSignatureDeletionGeneral.lean`: deletion/reachability theorem generalized to any linearly ordered invariant signature;
- `QSIGInvariance.lean`: permutation invariance of `qprimary`, `codeg`, and `qsec`.


## Parent-side incremental implementation of the exact qsig comparison

The exact child computation has a much cheaper equivalent parent-side form. Let parent degrees be `d[x]`, parent codegrees `c[x]`, and parent primaries `p[u]`. For a legal size-`s` candidate `S`, write `D=sum_{x in S}d[x]`.

Primary keys in the child are:

```
primary'(u) = p[u] + |u∩S|       for existing u
primary'(S) = D + 6s
```

Legality implies every intersection `|u∩S|` is 0 or 1. For codegree, let `a[x]` be the number of parent lines containing `x` and intersecting `S`; equivalently the number of `y in S` such that pair `(x,y)` is already covered. Then:

```
codeg'(x) = c[x] + D - d[x] + s - 1   if x in S
codeg'(x) = c[x] + a[x]               if x notin S
```

Thus qsec can be evaluated using only parent `(d,c,p)`, line intersections with `S`, and the small arrays of at most 13 vertices / 11 lines. No child-wide degree or codegree recomputation is needed.

An independent scalar validator using this direct exact incremental comparison (with no weighted-hitmax prefilter) replays the same stream as `VALID` in about `3.4 s`, faster than the weighted-primary baseline despite producing fewer edges. The formulas were also compared against direct child recomputation for all `85,550,529` legal candidates across all scan states; there were zero mismatches and exactly `9,255,517` acceptances. They are now formally proved in `QSIGIncremental.lean` (`qprimary_insert_line`, `qprimary_insert_candidate`, and `qsec_insert_line_parentside`) with clean axioms.


## Edge distribution by parent level

These are exact accepted-edge counts in the full stream. `sizes3/4/5` count accepted candidate sizes; all entries at a parent level produce children at the next level.

| parent level | D | R-id | R-perm | size3 | size4 | size5 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 3 | 0 | 2,285 | 286 | 715 | 1,287 |
| 1 | 12 | 0 | 3,193 | 255 | 1,032 | 1,918 |
| 2 | 60 | 0 | 5,171 | 284 | 1,862 | 3,085 |
| 3 | 285 | 0 | 9,632 | 416 | 4,158 | 5,343 |
| 4 | 1,606 | 0 | 23,187 | 771 | 12,086 | 11,936 |
| 5 | 8,666 | 0 | 53,432 | 1,662 | 36,574 | 23,862 |
| 6 | 52,828 | 37 | 134,745 | 4,756 | 158,779 | 24,075 |
| 7 | 263,034 | 249 | 307,646 | 19,226 | 473,501 | 78,202 |
| 8 | 552,113 | 1,924 | 319,699 | 101,173 | 772,563 | 0 |
| 9 | 3,647,787 | 17,003 | 829,465 | 574,744 | 3,919,511 | 0 |
| 10 | 2,729,981 | 103,986 | 187,488 | 3,021,455 | 0 | 0 |

## Terminal row extraction

The dense target rows are extracted in the same state order. Each row record is:

| size | meaning |
|---:|---|
| 4 | stream state index `u32` |
| 4 | terminal ordinal `u32` |
| 1 | line count `k` |
| 1 | reserved zero byte |
| `2k` | sorted line masks as `u16` little endian |

A state is included exactly when `6<=k<=11` and its support has at least 12 vertices. The extracted qsig stream has exactly `7,157,240` rows and `217,762,204` bytes. Terminal witnesses must be indexed by this ordinal order or directly by stream state index; catalog-order or weighted-stream-order witnesses are not interchangeable because first-discovery representatives and order can differ.
