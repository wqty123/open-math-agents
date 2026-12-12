# SICM completability and scan-semantics audit

## Actual DVFEC/SICM scan filters

Independent inspection of `validate_sicm0001.cpp` and `gen_sicm0001.cpp` shows no hidden
support-horizon, depth, colorability, or endpoint-degree pruning.  The computed `pcgs`
array is never used.  For a parent `R`, candidate size `s in {3,4,5}`, and candidate mask
`x`, the complete rejection logic is:

1. `cost(R)+cost(s) > 23` — the candidate is outside the scan-lane domain;
2. `s < maxLineSize(R)` — fail size domination and likewise stay outside the active
   scan-lane domain (the implementation increments and then decrements the lane counter);
3. some existing line intersects `x` in at least two vertices — illegal;
4. when `s = maxLineSize(R)`, compute candidate intersection count `cc` and maximum
   updated tied count `max_i(base_i + hit_i)`; reject if `cc` is smaller;
5. otherwise emit a definition/reference transition.

Thus the only viability conditions are size range, pairwise linearity against the parent,
and cost.  There is no additional viability condition to justify.

## Depth/cardinality cap

The generator scans parent levels `0..10` and hence constructs children through level 11.
This is not an extra pruning rule.  Every line has cost at least 2, so a level-12 family
would have cost at least 24 and cannot satisfy the global bound 23.  Conversely a level-11
parent already has cost at least 22, so no further triple insertion can fit the budget.
The hard loop bound is therefore a sound consequence of the cost arithmetic.

## Support horizon

The formula

```
T ≤ support(W1).card + 3 * ((23 - cost(W1)) / 2)
```

does not occur in DVFEC/SICM.  It cannot cause omissions in this certificate family.
The older mathematical proof of the formula is directionally sound as an overestimate of
possible future support: integer division is rounded down only after valid inequalities
`sum floor(cost/2) ≤ floor(sum cost/2) ≤ floor(remaining/2)`, and size 3/4/5 lines obey
`card U ≤ 3 * floor(cost(U)/2)`.  It is loose but sound.  Since SICM omits this pruning,
no horizon-bitplane reflection is needed for scan completeness.

## Pass/maximality direction

The implementation's SI pass test matches the exact maximal-deletion semantics:

- `s < maxLineSize(R)` is exactly failure of size domination;
- if `s = maxLineSize(R)`, the insertion-updated tied count of an existing tied line `m`
  is `base_m + hit_m`, where `hit_m` is whether `m` intersects `x`;
- requiring `cc ≥ max(base_m + hit_m)` is exactly the tied comparison form;
- `pass_iff_maximalSI_insert` proves this is equivalent to `MaximalSI (insert x R) x`.

There is no direction reversal found in the insertion recurrence: existing tied lines gain
one exactly when they intersect the inserted candidate, while the inserted candidate's
count is the number of existing intersecting lines.

## Reference-edge orientation

The SICM validator checks references in the forward orientation

```
childRepresentative = img e (insert x R)
```

by applying the packed permutation to the labeled child lines and comparing with the
stored representative.  This is the correct orientation for the existing
`si_dvfec_reach` interface.  The inverse-orbit interface uses `img e.symm child = insertion`;
`OrbitInverseBridge` and `SIScanStepInterface.certOrbitInverse_of_stream` correctly perform
that inversion.  No permutation repacking is needed, but the inverse step must be explicit.

## Dense-target / completability mismatch

The attached parent draft `CompletableBigline.lean` defines

```
DenseTarget C := ValidBigline C ∧ 12 ≤ support(C).card
```

whereas the actual finite dense leaf input `DenseBiglineInput` additionally requires
`6 ≤ C.card ∧ C.card ≤ 11`.  The upper bound 11 is a consequence of cost at most 23 and
minimum line cost 2, but the lower bound 6 is not a consequence of the other axioms.
For example, three disjoint 4-lines on 12 vertices have support 12, pairwise intersection
zero, cost 15, and only 3 lines.

This is not a scan no-omission bug: SICM overcovers all arithmetic-valid insertions,
including low-count states.  It is nevertheless a terminal/interface mismatch if the draft
`Completable` is presented as exact semantic completability for the finite dense leaf.
The corrected interface should use full `SAT2023EFLInterface.DenseBiglineInput`, as in
`E19m/SIScanStepInterface.lean` and `E19m/SICompletableDense.lean` in this handoff.

## Exact remaining scan-step interface

`E19m/SIScanStepInterface.lean` now states the kernel-facing proposition:

```
∀ R x, Certified R → x ∉ R →
  CompletableDense (insert x R) → MaximalSI (insert x R) x →
  ∃ Q π, Certified Q ∧ Q = img π (insert x R)
```

`E19m/SICompletableDense.lean` proves, with clean axioms:

- `CompletableDense F → ValidFam F` through arbitrary-subfamily heredity;
- erase heredity of `CompletableDense`;
- permutation invariance of full `DenseBiglineInput` and `CompletableDense`.

Consequently the scan's size/cost/linearity gates are necessary consequences of exact
completability, and no valid dense-target deletion chain is omitted by the arithmetic scan.

## Insertion-predicate audit addendum

The corrected artifact-level predicate should include freshness explicitly:

```
SIScanInsertionOK R x :=
  x ∉ R ∧ Legal R x ∧ SizeDominates R x ∧ TiedPass R x
```

`SIScanInsertionBridge.scanInsertionOK_iff_fresh_valid_maximal` proves, under parent
`ValidFam R`, exact equivalence with

```
x ∉ R ∧ ValidFam (insert x R) ∧ MaximalSI (insert x R) x
```

Two semantic points are essential:

1. Freshness cannot be derived from child validity/maximality alone.  If `x∈R`, then
   `insert x R=R` may remain valid and `x` maximal, even though there is no genuine
   insertion edge.  The scan itself need not test freshness separately because legality
   excludes duplicate lines through self-intersection, but the interface should retain it.
2. Parent validity is not optional.  The scan checks only the candidate against existing
   lines; it does not rescan internal parent consistency.  Consequently the exact bridge
   requires the certified-state invariant `Certified R → ValidFam R` (or at least validity
   of every scan-step parent).  Without that invariant the artifact predicate can accept
   insertions into internally invalid parents.

`SIMaximalEquivalence.maximalSI_iff_sigmax_sikey` is semantically correct: the concrete
`MaximalSI` cardinality/intersection comparisons are exactly lexicographic maximality of
`sikey`, and `icnt` is definitionally the same as `interCount`.  Thus the new scan-step
interface connects cleanly to the older `SigGood sikey` final-reduction chain.

## Compressed batch-certificate interface

`E19m/SIBatchCertificateInterface.lean` now gives the exact kernel-facing compressed
certificate obligation:

```
structure BatchScanCertificate Cert where
  hcertvalid : ∀ R, Cert R → ValidFam R
  hlane : ∀ R x, Cert R → ValidFam R → SIScanInsertionOK R x →
    ∃ child, Cert child ∧ ∃ π, child = img π (insert x R)
```

The file proves:

```
siggood_closure_of_batchScanCertificate
si_reach_of_batchScanCertificate
```

Thus bitplane/chunk verification does not need to reproduce the deletion induction or
canonical orbit proof.  It only needs to certify parent validity as an invariant and prove
the lane proposition for every scan lane.  Those two facts instantiate the already-proved
root coverage theorem.  Both theorems are rc0 with only `[propext, Classical.choice, Quot.sound]`.

## Direct lane-to-final-reduction bridge and validity transport

`SIScanToSigGood.sigGood_sikey_of_scanInsertionOK` proves the forward direction

```
x∉R ∧ Legal R x ∧ SizeDominates R x ∧ TiedPass R x → SigGood sikey R x
```

without any parent-validity hypothesis.  This is the correct direction for lane evidence:
the bitplane scan itself supplies exactly these scan-local facts.  Parent validity is still
needed for the reverse equivalence and as a compressed-certificate invariant, but not to
convert a passing lane into `SigGood`.

`ValidFamPermutation.validFam_img_iff` proves exact permutation invariance of arithmetic
validity.  It is the required transport step for maintaining `hcertvalid` across both
definition children and permutation-reference children.

## Mixed-size filtered-maxbase counterexample

The following independently rechecked family shows why `maxbase` must be filtered by
candidate line size:

```
parent:
  0x0a60 = {5,6,9,11}   size4 base2 hit1
  0x0681 = {0,7,9,10}   size4 base3 hit0
  0x0428 = {3,5,10}     size3 base3 hit1
  0x0510 = {4,8,10}     size3 base2 hit1
candidate:
  0x1818 = {3,4,11,12}  size4
```

All parent pairwise intersections have cardinality at most one; parent cost is 14.
The candidate has intersections `1,0,1,1`, hence insertion cost is 19 (not 23; the
cost subtotal does not affect the counterexample) and is legal.  Its candidate
intersection count is 3.  Correctly restricting ties to size-4 lines gives

```
max(2+1, 3+0) = 3
```

so the candidate passes.  Incorrectly using the cross-size global maximum allows the
size-3 line `0x0428` to contribute `3+1=4`, falsely rejecting the insertion.  Therefore
kernel reflection must include the size-equality filter in both `maxbase` and `ismax`;
pure-triple batches do not justify omitting it in mixed-size batches.  The row format of
`SIPP0001` already stores these quantities per `(lev,sz)` group, which is the correct
orientation.
