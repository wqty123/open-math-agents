# Scan backward/no-omission bridge status audit

Date: 2026-12-13.  Scope: existing abstract and stream-facing Lean interfaces, independent of the
xorshift/modpoly routing-key choice.

## Main correction

The backward deletion/no-omission bridge is **not** a blank mathematical missing piece.  The
abstract induction and stream-facing coverage implications already exist and now compile in the
current combined source environment with only standard axioms.  The remaining blocker is finite
production evidence validation/instantiation, not invention of the backward induction principle.

Fresh compile results:

```text
NeededScanCoverage.lean: rc0
  all_needed_valid_certified_of_stepClosed       [propext, Classical.choice, Quot.sound]
  needed_certOrbit_stepClosed                    [propext, Classical.choice, Quot.sound]
  all_needed_valid_certOrbit_of_scanStep         [propext, Classical.choice, Quot.sound]

CompletableScanCoverage.lean: rc0
  all_completable_certOrbit_of_scanInsertionCoverage   standard axioms
  all_denseTarget_certOrbit_of_scanInsertionCoverage   standard axioms
  not_completable_of_familyCost_ge22_of_support_lt     standard axioms

ScanWitnessStreamCoverage.lean: rc0
  certOrbit_of_countAlignedWitnessStream               standard axioms

SizeInterSatInterface.lean: rc0
  scanInsertionCoverage_of_satOKScanStream2_unionEndpoint  standard axioms
  scanInsertionCoverage_of_satOKScanStream2_union          standard axioms
  checkNodeScanStream2_sound                               [propext, Quot.sound]
  validBigline_of_unionCertifiedScanStream2                standard axioms
  masklt8192_of_unionScanStream2                           [propext, Quot.sound]

E19m/QuickScanMaskReflection.lean: rc0
  quickScanMask_iff_scanInsertionOK                       standard axioms
```

`clean_standard_axioms` grep found no `sorryAx`/`native` in these outputs.

## Repair required and applied

`SizeInterMaskCompute.lean` had bit-rot: `mask_intersects_iff_decode_encode` referenced
`inter_nonzero_iff`, but importing `E19m.Mod` is impossible because it duplicates
`E19AtomicMask.decode` already supplied through the `MiniMod` chain.  The file therefore failed
to compile cleanly and its printed scan-completeness theorems depended on `sorryAx` under the
error recovery semantics.

The repair proves the mask/intersection reflection locally from `MiniMod` primitives
(`encode_decode`, `encode_inter`, `count_encode`, `count_zero_iff`).  After the repair:

```text
SizeInterMaskComputeCore rc0
SizeInterMaskCompute rc0
SizeInterCertificateComputeCore rc0
SizeInterSatInterface rc0
```

The repaired file is `lean_tree/SizeInterMaskCompute.lean`.

## Precise remaining gap

The compiled theorem already gives:

```text
satOKScanStream2 ... = true
+ permutation validity
+ memory membership completeness
⇒ every certified-family scan insertion whose child is completable is covered up to orbit
```

and `CompletableScanCoverage` turns that scan-step obligation into universal dense-target orbit
coverage.  Therefore the production-critical gap is exactly finite evidence instantiation:

1. evaluate or reflect `satOKScanStream2` for the real scanstream nodes/witnesses;
2. validate `validBlocksBits` / row reconstruction for memory rows;
3. validate permutation application and catalog membership for consumed internal witnesses;
4. validate terminal row legality/cost for cost-22/23 insertion children;
5. connect the shard-local memory oracle to the global catalog without duplicating the full tree;
6. do all of the above in lane-bitplane/batched form because scalar list evaluation is already
   measured as production-infeasible.

In other words, “backward no-omission” should no longer be described as an unformulated theorem.
It is a compiled conditional theorem whose finite computational hypothesis remains unclosed.

## Interaction with routing keys

None of the above depends on modpoly versus xorshift16.  Routing keys only choose which terminal
rows/coloring shards own which leaves.  Scan backward coverage is global or need-guarded and can
proceed independently of that decision.
