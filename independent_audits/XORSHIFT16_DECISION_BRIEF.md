# Xorshift16 routing-key decision brief

## Recommendation

Replace the modular-polynomial routing key with the measured multiplication-free 16-bit xorshift/add key
before mass-producing fused leaves. The modular key is balanced, but every scalar Lean evaluator measured so
far is nonproduction-viable and bit-sliced 64-bit multiplication is structurally expensive. The replacement
now has exact distribution data and positive kernel canaries for every arithmetic primitive needed for
minparent validation.

This is still a decision point, not an implemented production switch. Changing the key invalidates existing
modpoly ordinals/cuts/endpoint trees, so it must happen before fused-leaf mass production.

## Exact candidate

All color arithmetic is modulo `2^16`:

```text
y = x + c                         mod 2^16
z = y xor (y >>> 7)
w = z + (z <<< 3) + 31159         mod 2^16
mx(x,c) = w xor (w >>> 5)
```

Four WL refinement rounds. Constants are low 16 bits of the existing constants:
`54929, 52015, 30731, 39043`; final edge term is `mx(e4,39043)+3*e4`.
Packed key is `(support*16+card)*2^16 + low`.
Exact endpoint-prefix candidate: `xorshift16_endpoint_prefix_candidate.txt`; estimated endpoint length is
**1991/2000 chars**.

## Exact distribution measurements

Closure-aware cap4096/node6000 simulation over all 7,157,240 terminal rows:

| metric | xorshift16 round4 | modpoly round3 |
|---|---:|---:|
| shards | 1783 | 1785 |
| total closure nodes | 8,687,130 | 8,677,587 |
| nodes max | 6000 | 6000 |
| rows max | 4096 | 4096 |
| type2 max | 1131 | 1194 |
| assigned-key distinct | 182,137 | 353,903 |
| same-key group max | 1407 | 3218 |

Essential scan metadata worst is about `4*6000+8*1131=33,048` bytes, marginally better than modpoly.

Full candidate details: `XORSHIFT16_ROUTING_KEY_AUDIT.md`.

## Kernel arithmetic canaries

All are positive/negative controlled and pushed on `devin/keyspec-20261213`.

| component | result at 4096 lanes | artifact |
|---|---:|---|
| complete low-key circuit incl. v0/e0, missing slots, 4 WL rounds, final aggregation | rc0, 4.20s, RSS915MB, source240KB | `scanstream_v4_xorshift16_key_full/` |
| maximal-SI candidate masks | rc0, 2.04s, source208KB | `scanstream_v4_bitplane_maxsi/` |
| variable-length cross-lane min-key comparisons | rc0, 3.87s, source73KB | `scanstream_v4_xorshift16_minparent_cmp/` |
| lane-varying permutation application | rc0, 2.78s | `scanstream_v4_bitplane_perm_apply/` |

The key full negative control correctly rejects a one-bit corrupted expected key. MaxSI, comparator, and
permutation negative controls also reject.

## Candidate-count measurement

Exact terminal-row maximal-SI deletion candidate counts:

```text
total candidate variants 10,580,210
mean 1.47825 per row
unique candidate 5,391,375 / 7,157,240 rows (75.3%)
max 11
```

Thus minparent validation does not need worst-case 10-11x replication. Variable-length contiguous lane
packing plus shift-comparison is sufficient in principle.

## What remains open

These canaries do not close the proof. The remaining hard items are integration and mathematics, not raw
arithmetic:

1. bitplane-to-Finset semantic reflection for rows, cardinalities, intersections, WL colors, and key text;
2. group/candidate metadata binding: the lane stream must prove it contains exactly the maximal-SI deletion
   variants, in valid contiguous groups, with the claimed minimum first;
3. memoized scan-row reconstruction integrated with type1/type2 permutation application and lane batching;
4. high-key/range validation and ordinal/catalog alignment;
5. the independent backward deletion/no-omission scan-completeness bridge;
6. regeneration of manifests/ordinals/endpoints if the key switch is approved.

## Decision requested

Approve or reject xorshift16 now. If rejected, the remaining plausible route is a specialized modpoly
bitplane/multiplication evaluator, but current evidence says that is substantially harder and slower. If
approved, scan-side production should regenerate key-sorted artifacts using the exact candidate above rather
than investing further in modpoly-specific evaluator infrastructure.
