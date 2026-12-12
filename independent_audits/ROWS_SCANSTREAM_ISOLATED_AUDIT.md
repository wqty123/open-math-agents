# Rows-as-keys scanstream isolated audit — 2026-12-12

`ScanStreamV2RowsMicro3158.lean` was rebuilt in the corrected isolated LEAN_PATH environment after assembling its missing recursive dependency closure.

Result: rc0 in about 11s. Printed axioms:

- `nodes3158_sat`: `[propext]`
- `scan652_semantic`: `[propext, Classical.choice, Quot.sound]`
- `micro3158_semantic_step`: `[propext, Classical.choice, Quot.sound]`

Required reproducibility correction: `MaxDeletionReach.lean` must import `Mathlib.Tactic` because it uses `induction'`. `MaxDeletionReach.lean` and `MaxDeletionWeighted.lean` were missing from the previous handoff dependency set and are now included.

Important integration result/caveat: this micro test validates the fixed-order rows-as-keys witness-consumption semantics for one concrete parent/candidate. It does not yet use the generic edge-variable bitplane `scanVarPass` reflection. The bitplane theorem proves `SizeInterScanSemantics.ScanInsertionOK`, while this interface consumes `E19SIScanInsertionBridge.SIScanInsertionOK` through scalar `quickScanMask` reflection.

This exposed a real namespace collision: `E19m/SizeInterMaximality.lean` duplicated root `SizeInterMaximality.lean`, so the bitplane chain and rows interface could not even be imported together. The fix is to use the root module in `E19m/SIScanInsertionBridge.lean`; after that both chains coexist. `ScanInsertionAdapter.lean` now proves both directions between `ScanInsertionOK` and `SIScanInsertionOK` under the usual parent-row size-range hypothesis, axiom-clean. A further combined isolated build including the coloring bitplane reflection chain, scan chain, rows micro test, and this adapter also completed rc0, so the three semantic frameworks can coexist. Remaining work is wiring this adapter plus lane/plane alignment into the fixed-order stream computation, not proving another scan semantics theorem.
