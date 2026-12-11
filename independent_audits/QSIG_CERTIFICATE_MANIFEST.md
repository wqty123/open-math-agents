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

## Strict cyclic terminal certificate refinement

`/tmp/d13mp001_qsig_cyclic.bin` is the preferred terminal certificate format. Every one of the 7,157,240 qsig dense rows is covered by the strict cyclic/modCert semantics with empty override list; no generic rowwise terminal replay is needed.

- raw size `7,167,520`; sha256 `585ab9b9594660a3609b6dd8e6dea51a8bda078ba5a8b861869ffba0fb67543a`
- xz size about 3.5MB; sha256 `3eb06bf55b80049a158fb41c280f670dff98863aa3c7941819c532b3822f1188`
- independent deterministic-oracle validator result `VALID rows 7157240 valid 7157240 greedyfail 0`
- full specification in `D13MP001_qsig_cyclic_spec.md`

The certificate stores only a 1,264-entry fixed permutation table plus one escape-coded permutation index per row. Colors are recomputed by a deterministic first-fit cyclic oracle and validated against the existing `termRowOK`/`modCertOK` semantics.

## Dense row composition distribution

Exact size-composition distribution of the 7,157,240 target rows (`T/Q/V` = triples/quadruples/quintuples):

```
K6 T3Q3       1,735
K6 T4Q1V1     2,237
K6 T4Q2       1,514
K6 T5V1         619
K6 T5Q1         567
K6 T6            93
K7 T4Q3      19,428
K7 T5Q2      15,909
K7 T6V1       4,576
K7 T6Q1       5,909
K7 T7           838
K8 T6Q2     151,936
K8 T7V1      31,115
K8 T7Q1      56,266
K8 T8         7,735
K9 T8Q1     465,360
K9 T9        65,557
K10 T9Q1  3,140,338
K10 T10     470,945
K11 T11   2,714,563
```

The two dominant lanes (`K10 T9Q1`, `K11 T11`) are 5,854,901 rows, about 81.8%. This is composition information for all dense certificate rows, not merely no-extension terminals.

### Preferred v2 terminal oracle

`D13MP002` supersedes `D13MP001` as the preferred strict cyclic terminal certificate. It uses original input block order for deterministic first-fit coloring, removing the v1 per-row `(popcount,index)` sort. Coverage remains exact.

- raw size `7,175,118`; sha256 `d0d7fb495f78f120a7a35286cd305c5b3a6386cc85c2f7c5310da9340e0c3e66`
- xz size about 4.5MB; sha256 `6bcd1636bd5d141b39fb2e490bf99fd6e99b70a5000c33e98c55dbb6ebe7d7c5`
- independent validator result `VALID rows 7157240 valid 7157240 greedyfail 0`

Candidate-major terminal alignment is also closed: `/tmp/d13mp002_qscm_cyclic.bin` has raw sha256 `9b100c468303667e0b5a9985eb712cafc77a797a5d2a89c3729b0ad458a2478d`, size `7,175,216`, and independent validation `VALID rows 7157240 valid 7157240 greedyfail 0` against candidate-major target rows sha256 `39cd4e6b3e32f674a77fab10ac72ddf8e44c0950a494135554d5cb3e029234ec`.

Fixed-stride implementation variant: `D13MP003` stores the same permutation indices as fixed `u16` entries, removing variable-length parsing. Parent-major raw sha256 `08bc533fe14a8e57700975918d4baaf8944ae3e2c3adc1bc37ca3e1735adccb7`; candidate-major raw sha256 `588d8cc78befbdb56f6b9b7bae11e6db968f42529a968ca5912621dff4565694`; both validate `7157240/7157240`.

