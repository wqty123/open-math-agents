# ScanMem4096 computational canary audit

Status: computational prototype, not yet an OMA production leaf.

Data selection:
- 4096 real SS01 parent lanes: first 4096 pure-triple K9 cost18 states from the reconstructed stream row table.
- Fixed candidate mask 145 (vertices 0,4,7).
- External decision count: 3453 illegal, 392 reject, 251 accept. Every accept has childcost 20 and is therefore internal.
- All 251 accepted `(parent,candidate)` pairs were found in `/tmp/sicm0001_edges.bin`; after forcing definition edges to identity, all derived permuted child rows matched the referenced target exactly (`badtarget 0`). There are 251 distinct target rows and 8 distinct raw permutations.

Lean computational prototype:
- `/tmp/ScanMem4096Canary.lean`, 213,658 bytes after adding the scalar finite reflection check.
- Verifies bitplane illegal/reject/accept planes exactly by kernel `rfl`.
- Verifies all 251 perm-index-only derived child rows against position-hint extraction from catalog bitplanes.
- Verifies the 8-entry permutation table with `permOK5`.
- Adds a finite scalar reflection check comparing the expected accept bit with `quickScanMaskL` for every one of the 4096 lanes.

Measured optimized prototype (corrected parallel popcount + hoisted candidate intersection count):
- rc0 in 42.81s, peak RSS 2.45GB, file 216,355 bytes, sha256 `7303d3450e44562dc5ccba2188246b4cf1cd839fb438a8c5bfafabd32013fa5d`.
- An earlier draft used an incorrect final horizontal-sum step in `popc13`; the current implementation was externally checked against `Nat.bit_count` for all 8192 masks. This correction is essential: the older reflection was internally consistent but not semantically meaningful as a cardinality reflection.
- `scanmem_canary_compute`, representative scan-reflection chunks, and all four edge chunks report only `[propext]`.
- Important implementation rule: lookups must use the constant expected plane (`expAccept`); re-expanding the `accept` DAG inside every lookup is the difference between roughly 2.4GB and more than 13GB.

Known production gaps:
- This is fixed-candidate scan only; it does not yet exercise full fixed-candidate-order witness consumption across all triple candidates.
- The finite scalar reflection is computational. The production leaf still needs the semantic `quickScanMask ↔ ScanInsertionOK` bridge in a lint-legal form.
- The catalog chunk is shard-local and consists exactly of the referenced child rows. This is the intended untrusted-certificate shape, but the canary alone does not close the global catalog coverage/no-circularity obligations.
- No parent reduction interface exists yet for the shard-level step, so real `tools/check.sh` cannot yet be meaningfully run for the production target.
