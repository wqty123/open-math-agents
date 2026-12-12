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
5. `B31PositiveCompleteness` proves finite positive-candidate completeness: every size-five candidate intersecting parent line31 in at most one vertex has its encode mask in the explicit 406-mask list. The closed kernel enumeration over masks `0..8191` is currently about 23-26 s / 4.0-4.5 GB in the audit dependency environment. This is deliberately semantics-level completeness evidence, not the plane compute hot path.
6. `b31LaneExtractionMasks_correct` validates the width-512 extraction table against that 406-mask list.
7. `b31Plane_scanStep_bucket31` therefore proves the representative scan step from the actual bitplane witness, and `b31Plane_scanStep_orbit_bucket31` supplies the endpoint scan closure.
8. Coverage is the already formalized bucket31 uniqueness theorem; root/member validity are mask-reflection checks; coloring is vacuous because all catalog representatives have at most two lines.

## Measurements

Dependency-precompiled assembly compile: about 1.8 s / 1.9 GB. This excludes the deliberately expensive one-time positive-completeness enumerator. Component measurements in the same audit environment:

- raw width-512 plane checker: about 1.2-1.4 s / 1.8 GB, almost all dependency closure;
- semantic/assembly glue after dependencies: about 1.8 s / 1.9 GB;
- finite completeness module: about 23-26 s / 4.0-4.5 GB.

All key endpoint theorems print exactly standard axioms.

## Important caveats

- This is not yet packaged through real `tools/check.sh`; imports are still custom audit modules.
- The finite completeness enumeration is semantically satisfactory but too slow to duplicate blindly in many production leaves. For this toy endpoint it is within the global batch budget; production needs either shard-local enumeration, a faster bitplane enumeration circuit, or reuse through a parent-level common lemma.
- Bucket31 uses the old non-invariant `sum(2^v)` key only because it is an architecture canary. Production sharding must switch to the parent-level symmetry quotient plus invariant base-14/WL keys.
- No Erdos19 root claim follows.
