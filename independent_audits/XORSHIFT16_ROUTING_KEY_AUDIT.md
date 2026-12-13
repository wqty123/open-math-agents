# Multiplication-free 16-bit routing-key audit

Status: distribution-feasible replacement candidate, not an approved production key.
It has not yet been integrated into Lean/tree generation or validated by a bit-sliced Lean evaluator.

## Motivation

The round-3 modular-polynomial key is collision-balanced, but kernel evaluation is a production bottleneck:
scalar implementations cost tens of ms per key, and lane-bitplane evaluation must implement 64-bit
multiplication. The candidate below removes multiplication from every WL refinement/mixing step and narrows
the routing invariant to 16 bits, making bit-sliced validation much cheaper.

## Exact candidate

All color arithmetic is modulo `2^16`. The mixing function is

```text
y = x + c             mod 2^16
z = y xor (y >>> 7)
w = z + (z <<< 3) + 31159   mod 2^16
mx(x,c) = w xor (w >>> 5)
```

The vertex/edge update shape is the same as the existing endpoint, with four rounds rather than three:

```text
vs(vc,ec,v) = vc(v) + sum_{a incident to v} mx(ec(a),54929)   mod 2^16
es(vc,ec,a) = ec(a) + sum_{v in a} mx(vc(v),52015)           mod 2^16
v1/e1 ... v4/e4
key-low = card(F) + 13*support + sum_v mx(v4(v),30731)
        + sum_a (mx(e4(a),39043) + 3*e4(a))                  mod 2^16
key = (support*16+card(F)) * 2^16 + key-low
```

Constants are the low 16 bits of the older decimal constants:

```text
1234577 ≡ 54929, 314159 ≡ 52015, 161803 ≡ 30731, 891011 ≡ 39043 mod 2^16
```

The exact inline endpoint-prefix candidate is in `xorshift16_endpoint_prefix_candidate.txt`.
Using the current endpoint text around it, estimated endpoint length is **1991 Unicode characters**,
leaving 9 characters under the 2000-character lint cap before whitespace cleanup.

## Exact full-catalog measurements

Implementation: `test_xorshift16_exact_key_shard.cpp`, run against canonical scan edges and all
7,157,240 target rows. Important correctness details in this final implementation:

- every WL update is reduced modulo `2^16` before the next round;
- the final low key is masked to 16 bits before key ordering;
- support-12 and support-13 key orders are separate segments;
- equal assigned keys are never split;
- closure marginal node counts are exact scan-state membership counts.

Budget-6000 closure-aware greedy result:

| metric | xorshift16 round4 | modpoly round3 reference |
|---|---:|---:|
| shards | 1783 | 1785 |
| total closure nodes | 8,687,130 | 8,677,587 |
| nodes max | 6000 | 6000 |
| rows max | 4096 | 4096 |
| type2 max | 1131 | 1194 |
| assigned-key distinct | 182,137 | 353,903 |
| same-key group p99 | 168 | not recomputed here |
| same-key group max | 1407 | 3218 |

Detailed budget table:

```text
budget4000 shards2209 totalnodes8756824 nodes mean3964.157537 p50 3976 p90 3997 p99 4000 max4000 rows mean3238.570136 p50 3498 p90 3725 p99 3783 max3817 type2 mean226.080579 p50 143 p90 621 p99 785 max875
budget5000 shards1880 totalnodes8710732 nodes mean4633.368085 p50 4554 p90 4992 p99 5000 max5000 rows mean3807.042553 p50 4032 p90 4091 p99 4096 max4096 type2 mean265.644681 p50 154 p90 773 p99 981 max1082
budget6000 shards1783 totalnodes8687130 nodes mean4872.198542 p50 4494 p90 5972 p99 6000 max6000 rows mean4014.155917 p50 4067 p90 4092 p99 4096 max4096 type2 mean280.096467 p50 149 p90 827 p99 1034 max1131
budget8000 shards1764 totalnodes8678776 nodes mean4919.941043 p50 4473 p90 6116 p99 7347 max8000 rows mean4057.392290 p50 4075 p90 4093 p99 4096 max4096 type2 mean283.113379 p50 152 p90 834 p99 1049 max1473
```

At node budget 6000, the conservative essential scan metadata estimate is about
`4*6000 + 8*1131 = 33,048` bytes worst-case, or roughly 82KiB when projected as Lean hex literal data.
This is slightly better than the measured modpoly closure6000 worst case (33,296 bytes) despite much
cheaper arithmetic.

## Interpretation

Positive:

- no 64x64 multiplication anywhere in color refinement;
- only 16-bit carries are needed for bit-sliced addition;
- endpoint text fits the 2000-character budget;
- exact shard balance is compatible with cap4096/node6000 route-B fused leaves.

Negative/open:

- this is not yet validated by a Lean bit-sliced evaluator;
- switching keys invalidates existing modpoly manifests, ordinals, endpoints, and transport statements;
- distinct keys are fewer than modpoly, although measured collision maxima remain safely below cap4096;
- the hard scan backward no-omission problem is unchanged.

Recommendation: decide now, before mass-producing fused leaves. If modular multiplication remains the key
validation bottleneck, this is currently the best measured replacement candidate.
