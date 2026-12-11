# FullScan4096 independent audit

Artifact audited: kernel `fullscan4096.tgz` containing `FullScan4096.lean`, `FullScanNeg.lean`, `gen_fullscan.py`.

## Positive checks

- `FullScan4096.lean` independently compiles rc0 in about the reported time.
- `#print axioms fullscan_exact` reports only `[propext]`.
- `FullScanNeg.lean` independently fails rc1 at the modified accept/certificate equality, confirming real evaluation rather than vacuous typechecking.
- The theorem simultaneously checks parent-derived `icnt/maxbase/ismax` consistency and exact `illegal/reject/accept` lanes for the fixed first-4096 SISB microbatch.
- The scan pass formula is the exact agreed `(cc>mb) ∨ (cc=mb ∧ ¬hit)` shape.
- The cost test `cost < 22` is correct specifically for a triple candidate: existing cost plus triple insertion cost 2 must stay at most 23.

## Scope limitations

This is a valid fixed microbatch prototype, not yet a universal scan kernel:

1. It hard-codes candidate mask 145 (vertices 0,4,7), parent level 10, and exactly ten line planes.
2. `ismax` is recomputed only as `icnt = maxbase`. This is correct for the pure-triple first microbatch, but not for mixed-size parent groups: the general SI predicate must restrict to lines whose size equals the candidate size.
3. Parent-line pairwise linearity is not reproved here. That is acceptable if it is supplied by the enumeration/state validity side, but it must be explicit in the final universal scan semantics.
4. The generator depends on `/tmp/gen_parentcheck.py` and `/tmp/sisb001v2.bin`; the former is only in the separate parentcheck archive and the latter is the external corrected SISB artifact. This is fine for a prototype, but the final artifact suite should package generator dependencies together or use the frozen SISB path/format directly.
5. The zero-padded-line behavior is arithmetically benign for hit/count/conflict because zero masks do not intersect the candidate, but final specifications should state this explicitly.

## Conclusion

No correctness defect was found for the stated fixed pure-triple microbatch. The main generalization blockers are candidate/level parametricity and size-aware `ismax`; these are engineering/generalization issues rather than evidence against the prototype's arithmetic.
