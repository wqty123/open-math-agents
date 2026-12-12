# Bucket31 plane-native endpoint audit

Status: first complete plane-native scan/mem-oracle toy endpoint assembled in Lean. This is an architecture canary, not a production shard and not a proof of Erdos19.

## Main new artifact

`B31PlaneAssembly.lean` proves

```lean
theorem b31PlaneLeafEndpoint : LeafEndpoint 31 32
```

with axioms exactly

```text
[propext, Classical.choice, Quot.sound]
```

Unlike the earlier scalar replay endpoint, the scan/reference portion now consumes the real width-512 bitplane witness in `B31RawPlane512.lean` and reflects it lane-by-lane into object-level scan and orbit semantics.

## End-to-end chain now closed

1. `B31RawPlane512.check_sat` validates all 406 positive scan insertions plane-wise:
   candidate size/intersection, lane-varying permutation validity, muxed two-row family equality, active-mask coverage. Pure Nat/Bool kernel check; axioms `[propext]`.
2. `BitplaneBucket31Semantic.scanInsertionOK_of_b31CandidateScanPlane_lane` reflects the scan plane at one lane into the complete `ScanInsertionOK` structure for singleton parent `{line31}`, including cost, size dominance and tied intersection count.
3. `certOrbit_of_laneVaryingUnorderedReference` reflects lane-varying inverse-permutation mux plus unordered row-set equality into `CertOrbit`; no sorted-row or trusted canonical-order assumption remains.
4. `encode_laneLine_eq_extractMask13` / `laneLine_eq_decode_extractMask13` give pure-Nat lane extraction alignment.
5. `B31PlanePositiveCompleteness` now proves finite positive-candidate completeness plane-natively. Structural `BitplaneCounterPlanes` lanes satisfy `laneBit(counterPlane n v) lane = lane.testBit v`; therefore width-8192 lane `m` decodes exactly to the candidate encoded by `m`. The scan plane is proved complete in the converse direction, and one pure Nat/Bool kernel check validates `scanPlane &&& not(positivePlane) = 0`. No `List.range 8192` scalar candidate enumeration remains.
6. `b31LaneExtractionMasks_correct` validates the width-512 extraction table against that 406-mask list.
7. `b31Plane_scanStep_bucket31` therefore proves the representative scan step from the actual bitplane witness, and `b31Plane_scanStep_orbit_bucket31` supplies the endpoint scan closure.
8. Coverage is the already formalized bucket31 uniqueness theorem; root/member validity are mask-reflection checks; coloring is vacuous because all catalog representatives have at most two lines.

## Measurements

Dependency-precompiled assembly compile: about 1.8 s / 1.9 GB. This excludes the deliberately expensive one-time positive-completeness enumerator. Component measurements in the same audit environment:

- raw width-512 plane checker: about 1.2-1.4 s / 1.8 GB, almost all dependency closure;
- semantic/assembly glue after dependencies: about 1.8 s / 1.9 GB;
- finite completeness prototype module after the structural counterplane reflection: about 1.6 s / 1.8 GB including dependency closure.

All key endpoint theorems print exactly standard axioms.

## Important caveats

- This is not yet packaged through real `tools/check.sh`; imports are still custom audit modules.
- The former scalar finite-completeness enumeration has been replaced by structural lane-counter/bitplane reflection. This removes the largest proof-local enumeration bottleneck, but production still needs mini-runtime trimming, exact WL serialization, and per-shard catalog/scan generation before full-scale performance claims.
- Bucket31 uses the old non-invariant `sum(2^v)` key only because it is an architecture canary. Production sharding must switch to the parent-level symmetry quotient plus invariant base-14/WL keys.
- No Erdos19 root claim follows.

## Real `tools/check.sh` production-shaped canary

The endpoint has now been repackaged as a self-contained production-shaped step and passed the real local checker:

- statement: `production_canary/statement-toy-scan-bucket31.lean`
- reduction: `production_canary/reduction-toy-scan-bucket31.R1.lean`
- proof: `production_canary/proof-toy-scan-bucket31.R1.H1.plane-native.lean`, 294,711 bytes (<512 KiB)
- verdict: `accepted`; reason `kernel accepted; axioms within propext, Classical.choice, Quot.sound`
- scan-mini-runtime plane-native checker timing: lint 0.52 s, stage 1.30 s, imported-module build 3.71 s, final Lean 17.49 s, audit 0.05 s, total 23.21 s; peak RSS about 7.54 GB
- previous plane-native timing before scan-mini-runtime trimming was total 28.67 s / final Lean 22.88 s / 8.12 GB / 401,415 bytes; previous bitset/scalar-enumeration timing was total 42.69 s / final Lean 36.38 s; first-pass timing before bitset membership optimization was total 52.22 s / final Lean 46.20 s
- exact axiom line: `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`

The proof inlines 52 audit modules. The scan mini-runtime replaces full `E19m.Mod` with `E19m.MiniMod` (encode/decode/count and the few bit-count lemmas needed by scan) and trims coloring-only `Colored`/`termRow` certificate theorems out of `E19m.Bridge`; this removes about 107 KiB of inline source without changing endpoint semantics. The first import is exactly `OMAReductions.R_toy_scan_bucket31_R1`, followed only by `Mathlib`; there are no custom helper imports, no `#print`, `#eval`, `#check`, double quotes, or global `set_option`. The final theorem is exactly `theorem OMA.solution : OMA.R_toy_scan_bucket31_R1.H1`.

Important packaging observations:

1. A source file may legally end inside an open namespace. Naively concatenating modules therefore nests all later modules inside that namespace; this initially made root `wfBlocks` invisible. The generator must close each module's still-open namespaces at module boundaries. After that fix the inline proof compiled.
2. The proof is only the H1 step of a toy reduction. H2 has also been checked as noted below; the production architecture result is the H1 endpoint witness packaging, not the toy root statement.
3. The toy problem id had to be registered in local `data/extra.json` for lint. That registration is harness plumbing, not mathematical evidence.
4. The check used the old non-invariant bucket31 interval `[31,32)` because this validates endpoint/certificate architecture. It does not endorse that key for production sharding.

### H2 toy closure

The auxiliary H2 step (bucket31 uniqueness) also passed the real local checker:

- proof: `production_canary/proof-toy-scan-bucket31.R1.H2.lean`, 202,356 bytes
- verdict: `accepted`; reason `kernel accepted; axioms within propext, Classical.choice, Quot.sound`
- checker timing: lint 0.47 s, stage 1.36 s, imported-module build 3.75 s, final Lean 15.31 s, audit 0.06 s, total 21.07 s

Thus both toy R1 step targets are independently kernel-accepted. H2 is intentionally auxiliary harness structure; H1 is the meaningful endpoint witness canary.
