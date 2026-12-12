# Modular key cost under the finite-enumeration shard schema (2026-12-13)

Status: audit/design correction, not a production proof artifact.

## Benchmark update

A pure `List Nat`/13-bit-mask implementation of the complete round-2 modular key was benchmarked
on the same 100 K11 rows used for the earlier typed-`Finset` benchmark.

Incremental compile cost over the same baseline:

| implementation | incremental cost |
|---|---:|
| typed `Finset` semantic key | about **55–56 ms/row** |
| pure mask/list key | about **34–36 ms/row** |

Approximate component increments per row:

- initial vertex-color computation: about 15 ms;
- through round 2 vertex/edge colors: about 22–24 ms;
- full key: about 34 ms.

Replacing `bitIndices.length` with an unrolled 13-bit popcount did not materially improve cost.
Thus maskification helps but does not make naive per-row kernel key evaluation production-viable.

## Architectural correction

Under kernel's finite-enumeration shard schema, this cost should normally **not be paid inside
production leaves at all**.

The exported coverage obligation is:

```lean
∀ G, V G → D G → lo ≤ key G ∧ key G < hi →
  ∃ F ∈ T, ∃ e, G = image e F
```

The key interval is a hypothesis on the arbitrary input `G`. A leaf does not need to validate
the key of every catalog row:

- extra catalog members outside the interval are harmless;
- scan/catalog/hash/cursor/key-like evidence is untrusted proof-internal hint data;
- catalog membership and scan-reference edges are validated directly plane-wise;
- when a representative is only known up to permutation, the already-proved invariant theorem
  `key (imageFamily e B) = key B` transports interval membership without computing the key.

Consequently the correct solution to the key-cost problem is architectural: keep modular keys
in reduction statements and offline shard generation, but keep key evaluation out of leaf-local
kernel computation. Plane-native key arithmetic is only needed if a future design makes the key
part of canonical serialization validation or explicitly requires row-key validation. Neither
is required by the finite-enumeration schema.

This strengthens the case for the modular round-2 key: its invariance proof is already cheap
and standard-axiom clean, while its poor scalar kernel evaluation cost is mostly irrelevant.
The remaining key-selection criteria are bucket distribution, interval/merge convenience, and
the small inline hypothesis expression—not per-row `decide` cost.
