# Kernel-reflection architecture audit — exact-five/highpair streams

Date: 2026-12-11.  Scope: independent audit of kernelization architecture for the keyed exact-five streams; not a Lean proof.

## Main architectural conclusion

The highpair/support13 endpoint only needs a proper 13-coloring of the exact completion family.  It does **not** need to re-verify the StrongLow degree-producing construction once a full proper large+pair coloring is supplied.  The StrongLow witness is one way to construct that coloring; after conversion, kernel reflection can treat the stream simply as a finite list of proper-coloring certificates.

Consequently the endpoint layer should be split as follows.

1. **Enumeration/row-shape layer** certifies each canonical row once:
   - large masks are distinct, size 3–5, pairwise linear, correctly ordered/packed;
   - pair masks are exactly the uncovered-pair complement;
   - the packed row is linked to the enumeration tree/no-omission certificate.
2. **Endpoint color layer** repeats only:
   - a cheap row-link or explicit permutation/isomorphism link;
   - a color-stream properness scan over large masks plus pair masks.
3. **Semantic layer** needs only the already existing completion representation and isomorphic-row transport pattern, plus a soundness theorem for the fast color scan.

This avoids re-running row-shape/complement validation for every endpoint use.

## Approximate kernel-cost measurements

These measurements are indicative, not precision benchmarks: samples and depths differ, and some runs had CPU contention.  Times are wall-clock marginal cost after subtracting a baseline `lake env lean` invocation unless stated otherwise.

| checker shape | approximate marginal cost | assessment |
|---|---:|---|
| packed exact-five semantic checker (`exactFivePackedKernelCertificateOK`) | ~1.15 s/row in batch20 | infeasible for millions of rows |
| `ExactFiveFast` semantic-style checker, distinct100 | ~455 ms/row, 4.24GB total | infeasible |
| full row-shape+complement+color validator, distinct100 | ~590 ms/row, 2.08GB total | infeasible per endpoint row |
| existing `checkColor13` with complement reconstruction, distinct100 | ~112 ms/row | too slow |
| explicit-list `checkColorGo13`, no complement reconstruction, distinct100 | ~49–55 ms/row | possible but not ideal |
| packed-mask/list-driven separate-accumulator scan, distinct100 | ~41 ms/row | only modest gain |
| unified numeric-accumulator packed scan, distinct100 | ~12 ms/row | currently best practical endpoint scan |

The unified scan is about 4x faster than the semantically transparent separate-accumulator scan.  The main reason is that it performs one shifted bitwise intersection/addition per line instead of updating one of thirteen separate vertex-usage masks.

## Recommended soundness bridge

Do not re-prove hypergraph geometry for the fast unified scan.  Instead prove a bitwise equivalence/transport theorem:

- invariant: the unified accumulator is the sum/shift packing of the thirteen separate color accumulators;
- before overlap occurs, addition and bitwise-or agree on disjoint 13-bit color lanes;
- `(acc &&& (m <<< 13*c)) = 0` is equivalent to disjointness of the current mask from color-`c` usage;
- therefore success of the fast unified scan implies success of the separate-accumulator scan.

Then reuse/adapt the existing semantic proof around `checkColorGo13_spec`/`coloring_of_checkColor13` to obtain the proper coloring.  This isolates the new proof work to finite bitwise arithmetic, not coloring geometry.

The existing explicit list-order proof should be generalized so the line order is whatever packed order the stream uses.  Pair order itself is mathematically irrelevant once each mask is aligned with its color digit; the earlier low-major/high-major discrepancy was a serialization-alignment bug, not a semantic obstruction.

## Row-shape/complement legitimacy

R1's split prototype has the right architecture: `r2ExactFiveRowShapeOK` is expensive but only needs to be certified once per canonical enumeration row; `r2ExactFiveColorOnlyOK` is what endpoint streams repeat.

The count-based complement test is mathematically sufficient under these conditions:

- large blocks are pairwise linear;
- every listed pair mask has popcount 2 and is not contained in any large block;
- pair masks are strictly increasing/distinct;
- `covered_pair_count + npairs = 78`.

Then the listed pairs are distinct uncovered pairs and there are exactly as many as all uncovered pairs, so they are precisely the complement.  This avoids enumerating all 78 candidate pairs inside every endpoint-row kernel proof.

Canonical-row prefix sharing (reported by R1: about 61.7% of adjacent rows share the first 3 blocks) makes a trie/incremental enumeration certificate much more attractive than independent row-shape validation.  This is a compression and kernel-cost opportunity, but it is not by itself a no-omission proof.

## Serialization cautions

- Exact-five keyed streams use high-major `SplitCert.pairMasks` order: `j` outer, `i` inner.
- `allPairs13` in `OMASubmission_38905.lean` is low-major: `i` outer, `j` inner.
- Reordering is harmless if masks and color digits are permuted together; using the wrong order makes otherwise valid certificates evaluate false.
- Canonical vertex transport must permute vertices, large colors, and pair colors coherently.  Canonical row keys alone do not transport a witness to an arbitrary isomorphic target.

## support12 semantic separation

For support12/Hindman, three notions must remain separate in metadata:

1. support-mask-aware StrongLow endpoint demand (`gd(v)-7` only for supported vertices);
2. conversion of a StrongLow witness into a full exact-five coloring, where unsupported vertices still participate in residual edge-coloring;
3. actual support12 exact-five certificates.

The two d7/support12 conversion failures are construction-route failures, not mathematical counterexamples.  Overstrict witnesses remain valid, but unsupported-demand-zero witnesses do not automatically convert to exact-five colorings.

## Remaining hard gap

These streams are computational certificates only.  The decisive missing component is still a kernel-checkable enumeration/no-omission theorem: every mathematically possible critical exact-five row is isomorphic to a row in the certified canonical census.  Canonical deduplication, WL/nauty evidence, prefix compression, and independent rescans increase confidence but do not replace that formal completeness proof.

## Scale warning

The support-aware census counts partition the exact-five census exactly: support13 `1,841,429` rows plus support12 `530,051` rows equals the corrected census total `2,371,480`.  At the best current approximate color-only cost of 12 ms/row, checking all exact-five rows is about 7.9 CPU-hours even before enumeration/no-omission validation; support13 alone is about 6.1 CPU-hours.  Simple prefix tries over depth11 canonical rows save only about26–28% of row-block scans.  Therefore a straightforward per-row kernel proof is probably not practical as a prize artifact without much stronger structural compression or a fundamentally faster reflective checker.
