# Independent audit: shared terminal-compute artifact

Date: 2026-12-11
Scope: kernel session's regenerated `terminal_compute_artifact.tar.gz`, especially constant sharing, dense terminal rows, and semantic bridge integration.

## Independent rebuild results

### Dense core0/T12 terminal chunks

All 32 regenerated chunks were copied into the local formal-conjectures tree and independently compiled with `lake env lean`.

- 32/32 rc0
- 32/32 print `terminalChunkOK` with axioms exactly `[propext]`
- Terminal scan ranges are half-open `[termScanLo,termScanHi)` and contiguously cover `[0,4454)`:
  `(0,139), (139,278), ..., (4314,4454)`
- Every chunk uses the correct fuel shape `((termScanHi-termScanLo)+1) termScanHi termScanLo`.

### Shared/semantic dependency chain

Using the kernel session's refactored sources, all of the following independently compiled rc0:

- `E19m.TerminalCompute`
- `E19m.Mod`
- `E19m.Bridge`
- `E19m.Sat`
- `E19m.Term0`
- `E19m.E2E`
- `E19m.TargetViability`
- `E19m.SatTarget`
- `E19m.E2ETarget`
- `E19m.PackedTerminal`
- `E19m.TerminalEnumerationFromSat`

Important printed axioms:

- `E19PackedTerminal.scanTerminalNodes_sound`: `[propext, Classical.choice, Quot.sound]`
- `E19PackedTerminal.terminal_row_certificate`: `[propext, Classical.choice, Quot.sound]`
- `E19TerminalEnumerationFromSat.catalogTerminalComplete_of_saturation`: `[propext, Classical.choice, Quot.sound]`

## Constant-integration audit

The original copy-constant gap is fixed for terminal rows.

- Generated chunks import `E19m.TerminalCompute`.
- Their theorem directly calls shared `E19TerminalScan.scanTerminalNodes`.
- `scanTerminalNodes` in `TerminalCompute` calls shared `E19AtomicMask.termRowOK` for exact-support rows.
- Refactored `SatTarget.termRowT` also calls the same shared `E19AtomicMask.termRowOK` for type0 rows.
- Therefore `PackedTerminal.terminal_row_certificate` now connects the exact constant checked by the chunks to the semantic terminal-row soundness theorem.

Generated chunks still contain local optimized definitions used by their separate dense saturation machinery. That is not a terminal-row integration problem: the terminal theorem itself is parameterized only by `extOfNode`, `candAt`, and `termEntryAt`, while the exact-support test and terminal row check happen inside shared `scanTerminalNodes`.

## `setEqB` audit

The refactored `setEqB` list-membership implementation is semantically sound for this use.

- It checks bidirectional membership.
- `setEqB_toFinset` correctly concludes equality of `List.toFinset`.
- Duplicates do not matter because both sides are converted to finsets.
- The older bitwise `setBits` machinery is now unused legacy code, not a correctness dependency.

## Remaining integration gaps

These are not flaws in the terminal-row certificate itself, but they remain necessary before claiming canonical terminal coverage:

1. **Terminal rows are solved only where type1 count is zero.** Dense entries still cannot represent type1 fallback rows. Core0/T13 has exactly four type1 rows and cannot be claimed complete under the current dense format.
2. **Enumeration completeness is not yet closed.** `catalogTerminalComplete_of_saturation` is proved, but the actual semantic `satOKTarget` certificate remains expensive/unclosed according to the kernel session. The dense chunks' terminal scan does not itself prove saturation enumeration.
3. **Node-index inverse linkage is still needed.** `CatalogTerminalComplete` returns a trie/list `t`; dense rows are indexed by node index. Final assembly must prove every reachable `t` has a node index `n` with `extOfNode n = t`, and that the scanned ranges cover all such indices.
4. **Root canonical-core linkage is still needed.** To feed `CanonicalTerminalCoverageUpToPerm`, final glue must identify `stateOf core candL []` with the appropriate `coreCanonicalFamily ci` (or its permutation image).
5. **Core/T coverage must eventually include all five nonempty exact-target combinations**, with the core0/T13 type1 rows handled explicitly.

## Conclusion

The shared terminal-row refactor is a real integration improvement and survives independent recompilation. Core0/T12 terminal-row correctness is now credible kernel-certified evidence. The remaining high-risk obligation has shifted back to exact-target saturation/enumeration completeness and node-index-to-trie reflection, plus the four type1 rows in core0/T13.
