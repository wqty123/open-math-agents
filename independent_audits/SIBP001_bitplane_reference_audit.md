# SIBP001: SI bitplane shard and reference-edge audit (2026-12-12)

Status: independent audit of kernel bitplane prototypes against frozen SIPP/SICM artifacts. This is an engineering audit, not a replacement for Lean kernel proofs.

## Scan shard data source closure

Artifacts audited:

- `BenchGenericScan286Exact.lean` prototype for cost20 parent chunk `chunk_in_batch=3`, 4096 lanes, all 286 size-3 candidates.
- `/tmp/sipp0001_rows.bin` frozen parent-row artifact.
- `/tmp/sicm0001_edges.bin` frozen edge-struct artifact.

Independent checks:

1. Input planes: recomputed all 130 row-vertex planes, 52 vertex-degree planes, 4 maxbase planes, and 10 argmax planes directly from SIPP rows. Result: `802816` bits checked, `bad=0` (`audit_bitplane_input_exact286.py`).
2. Output passplanes: recomputed all 286 candidate passplanes directly from SIPP rows. Result: `exact=286`, `bad=0`, total pass bits `13680` (`audit_exact286_against_sipp.py`).
3. Witness prototype `BenchShardProto100` for level10/candidate81/chunk100: embedded bitstream positions exactly match independently recomputed pass lanes; parent order and semantic type/child/permutation records exactly match the edge-struct stream. Result: `positions_exact=True`, `parent_order_exact=True`, `records_exact=True`, counts `type0/type1/type2 = 2421/7/38`, packed witness payload about `5068` bytes (`audit_shardproto100.py`).

## Cursor invariants

- Cost20 pure-triple active parent IDs are perfectly consecutive across all `482568` scan lanes:
  `parent_id(chunk,lane) = 878608 + chunk*4096 + lane`.
  This permits an affine parent cursor for the dominant cost20 layer; no per-lane 24-bit parent ID is needed.
- In scan order, every definition edge child is exactly the next definition ID: type0 children are `1..7256375` with zero mismatches. Type0 child IDs can therefore be omitted, provided shard initial cursors or chaining are correct.
- Every reference is backward: minimum `nextdef-child` is 1, so there are no forward references.

Important format caveat: the older `/tmp/sicm0001_edges.bin` byte at offset 10 is only a definition/reference flag (`0/1`). Semantic type1/type2 must be derived by testing whether the raw 52-bit permutation is identity52. A regenerated semantic-byte export may instead store type0/1/2 directly; generators must not mix these versions.

## Payload observations

For cost20 chunk3, all 286 candidates have `13680` pass edges with semantic type distribution approximately:

- type0: `1766`
- type1: `9685`
- type2: `2229`

A simple uncompressed packed witness payload using 13-bit positions, 2-bit types, 23/24-bit reference child IDs, and 65-bit direct type2 permutations is about `79.5KB` binary. Since the scan/input prefix is about `158.5KB` in the prototype, one cost20 parent chunk can plausibly fit input+scan+positions+witnesses under 512KiB if passplanes are not duplicated.

Positions and passplanes are redundant: positions already determine the passplane. Store one canonical representation, not both.

## Permutation structure statistics

Global semantic type2 edges:

- total `3,805,127`
- distinct raw52 permutations `302,863`
- single transpositions: `1,087,477` edges (`28.58%`), only `22` distinct
- adjacent transpositions: `1,086,434` edges (`28.55%`), only `12` distinct
- any involution: `2,237,676` edges (`58.81%`), only `4,906` distinct
- non-involutions: `1,567,451` edges (`41.19%`), but `297,957` distinct

Inverse-pool statistics:

- self-inverse distinct: `4,906`
- non-self-inverse whose inverse also appears: `101,402`
- inverse never observed: `196,555`
- canonical inverse pool can reduce distinct validations to `252,162` (`-16.7%`)
- global edge/distinct reuse ratio is about `12.56x`, much larger than per-cost20-shard reuse (`mean about 2.46x`). A global validated permutation pool is therefore superior to shard-local permutation validation.

Critical level split:

| level | type2 edges | involution | adjacent involution | adjacent transposition | distinct perms |
|---|---:|---:|---:|---:|---:|
| 8 | 384,484 | 83.2% | 53.4% | 46.3% | 23,443 |
| 9 | 1,148,755 | 79.0% | 52.3% | 47.6% | 79,937 |
| 10/cost20 | 1,615,427 | 33.3% | 10.7% | 7.54% | 260,996 |

Thus adjacent-swap/involution fast paths are excellent for levels 8/9 but do not solve the dominant cost20 layer. Cost20 contains 86% of all distinct type2 permutations and requires global-pool plus bit-sliced application.

## Negative orientation result

Reorienting child representatives cannot eliminate most type2 witnesses. Under an optimistic binary model where reorientation can make the largest nonidentity permutation class identity but makes the definition edge nonidentity:

- current identity references: `1,603,266 / 5,408,393 = 29.64%`
- improvable children: `74,428 / 2,822,502`
- net extra identity references upper bound: `81,806`
- optimized identity fraction upper bound: `31.16%`

Therefore witness cost is not primarily an artifact of badly chosen child orientation. Do not pursue representative reorientation as the main compression route.

## Design implications

1. Use affine cursors where available, especially cost20 parent IDs.
2. Omit type0 child IDs and validate nextdef continuity.
3. Do not duplicate passplanes and positions.
4. Treat permutation validation as a global shared pool, not a per-edge recursive check.
5. Use typed structural paths for level8/9 adjacent swaps and involutions.
6. For cost20, prioritize bit-sliced permutation application and constant-DAG/pool sharing; local dictionaries alone are insufficient.
7. Witness cursor/order validation should be separated from semantic transformation validation so the latter can be grouped by permutation or bitplane lane.

## Audit scripts

- `audit_exact286_against_sipp.py`
- `audit_bitplane_input_exact286.py`
- `audit_shardproto100.py`
- `analyze_perm_structures.py`
- `analyze_perm_cluster_cost20.py`
- `analyze_perm_structure_by_level.py`
- `analyze_perm_by_candidate_cost20.py`
- `analyze_orientation_potential.py`
