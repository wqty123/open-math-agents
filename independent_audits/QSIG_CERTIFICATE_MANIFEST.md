# QSIG dense certificate manifest (2026-12-12)

This is the current preferred dense-H4 finite-certificate route.  All mathematical reduction
through `FiniteDenseH4` is compiled in `QSIGFinalReduction.lean`; the remaining work is kernel
extraction of the two executable interfaces `hscan` and `hterm`.

## Enumeration stream: DVFC0006

- file: `/tmp/dvfec_qs0006.bin`
- raw size: `28,384,608`
- raw sha256: `a9ea863eed1853df9ccce8247d54023889dd6490a3c5aba852a42933d75d0305`
- xz size: `5,340,812`
- exact counts: states `7,256,376`, edges `9,255,517`, D/R-id/R-perm `7,256,375/123,199/1,875,943`
- spec: `DVFC0006_qsig_spec.md`
- fastest validator: `validate_dvfec0006_incdirect.cpp`
- validated result: `VALID states 7256376 edges 9255517 ... scanstates 1147086 candidates 398250710 legal 85550529`

Optional transposed lane prototype:

- raw size `20,266,584`
- raw sha256 `9a06409ae62967a9fd8dd04908f1828d0ce1cab9f11608f686420e77e476a308`
- inverse checker exact

## Dense target row extraction

- file: `/tmp/target_rows_qs0006.bin`
- raw size: `217,762,204`
- rows: `7,157,240`
- raw sha256: `63fa58e671619464db785ac33aa4472a2845a8e76149c8d8a7ebfa32f48f8d10`
- xz size: about `29 MB`
- rows are in DVFC0006 first-discovery order and include stream state indices.

## Terminal certificate: D13GQSIG0006

- permutation table: `/tmp/d13g64_perms.bin`, 448 bytes, sha256
  `124db199e063b6d97b5c872a48bf02af878b9104f974d482e72436dbf3059f07`
- greedy codes: `/tmp/d13g64_qs0006_codes6.bin`, `5,367,930` bytes, sha256
  `be4331260f705ba83be24a1a9bdad53517e0629de7b2757b5b156af3598ee56e`
- explicit fallbacks: `/tmp/d13g64_qs0006_fallback.bin`, `293` bytes, sha256
  `4b9f407d767ab8ec8a971cdbde7b88e884bd0604db78d8c3cfbde9996802c598`
- validator: `validate_d13g64_qs0006.cpp`
- validated result: `rows 7157240 valid 7157240 invalid 0 fallback_valid 4`
- fallback stream indices/ordinals: `(8250,4729)`, `(8253,4730)`, `(10503,6643)`, `(63439,53403)`

## Lean mathematical chain

- `InvariantSignatureDeletionGeneral.lean`: generalized exact-child invariant-signature deletion.
- `QSIGInvariance.lean`: permutation invariance of qprimary/codeg/qsec.
- `QSIGExactKey.lean`: concrete lexicographic qkey and `qsig_exactchild_reach`.
- `QSIGDVFECCorrectness.lean`: enumeration reduction conditional on `hscan`.
- `QSIGFinalReduction.lean`: final theorem `finiteDenseH4_of_qsig_certificates`, conditional only on `hscan` and `hterm`.
- All printed axioms are exactly `[propext, Classical.choice, Quot.sound]`.

## Exact remaining obligations

```
hscan : ∀ i B, SigGood qkey (states i) B →
  ∃ j π, states j = img π (insert B (states i))

hterm : ∀ i,
  6 ≤ #(states i) ∧ #(states i) ≤ 11 ∧ 12 ≤ support(states i) →
  TerminalCertificateColoring (states i)
```

No canonicalization correctness, leaf insertion, line splitting, weighted hitmax theorem, or
additional mathematical reduction is needed.

## Negative audits / do-not-use routes

- Fixed-external-color line splitting is false on actual terminal witnesses.
- Pure qsec has fewer edges but roughly triples validator scan cost; not recommended.
- Refined sorted-neighbourhood/hash streams compress slightly more but cost two orders of magnitude more per scan; not recommended.
