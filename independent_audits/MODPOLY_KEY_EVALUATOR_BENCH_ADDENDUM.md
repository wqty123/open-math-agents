# Modpoly key evaluator benchmark addendum

Status: negative benchmark result, not production evidence.

Baseline artifacts measured in the mathlib kernel environment:

- `MaskBenchKeysum.lean`, 100 round-2 keys using the existing list/filter mask-native
  evaluator: rc0, **8.62s / RSS 7.50GB**.
- `MaskBenchKeysumFast.lean`, first simple fold/unroll variant: rc0, **10.37s / RSS
  7.82GB** — slower, because forcing all 13 vertex branches increases recomputation.
- `MaskBenchKeysumPacked.lean`, packed 13x64-bit vertex/edge color words intended to
  avoid repeated color evaluation: rc0, **10.57s / RSS 7.80GB**. The first key exactly
  matches the existing benchmark (`4045039862255731711210`), so the evaluator is correct
  for that sample, but there is no kernel speedup.

The empty-import baseline is about 5s / 6.8GB, so all three variants remain in the
roughly 35-55ms per key range. The endpoint uses the round-3 key, so production cost is
worse than these round-2 numbers.

Implications:

1. Naive scalar key validation is not production-viable for millions of rows/erasures.
2. Simply packing color vectors into big `Nat`s does not help; shifts/modulo and lost
   sharing offset any avoided recomputation.
3. Lane-bitplane arithmetic is unlikely to be a automatic win for this evaluator. The
   key is multiplication-heavy (`x*x` in every polynomial), and bit-sliced 64-bit
   multiplication has much worse asymptotic constant cost than scalar machine-width Nat
   multiplication.
4. A viable evaluator probably needs algorithmic sharing across erasures of the same
   row (incremental subtraction/update of color sums), not just representation packing.
   Alternatively, the scan architecture must avoid proving per-row min-key comparisons
   kernel-side, or use a cheaper mathematically sufficient routing invariant.

This benchmark does not rule out a straight-line incremental evaluator; it rules out
the obvious list-filter, forced-unroll, and packed-word representations.
