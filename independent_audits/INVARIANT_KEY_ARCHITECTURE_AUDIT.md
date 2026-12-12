# Invariant-key shard architecture audit

Status: design audit after the bucket31 production-shaped canary. This is not a Lean proof artifact and not a production shard freeze.

## Confirmed architecture constraints

1. Production sharding cannot use the old `sum(2^v)` bucket code. It is not permutation invariant and caused a labeled-family blowup already measured on bucket757.
2. The parent reduction must quotient by vertex permutations once, then descendant endpoints should quantify only over canonical representatives.
3. Whatever invariant key is frozen, key buckets must remain whole. Splitting one invariant key across unrelated shards breaks the endpoint coverage/routing contract unless the endpoint explicitly contains a secondary predicate.
4. Kernel's WL3 measurements make round3 incidence WL the first engineering-usable candidate: maximum about 2,997 rows/key, no mixed childK in the measured target rows.
5. Kernel's key-complete integrated-hard WL3 manifest is the correct default shape: hard rows remain in their key-complete shard. The earlier hard physical-isolation idea is incompatible with whole-key endpoints when hard/greedy rows share a key.

## Newly explicit risk: support is not parent-key pure

Kernel measured that round3 parent WL keys do not separate support12/support13 children: about 39k mixed keys and 2.19m target rows. This is expected mathematically: child support depends on whether the inserted candidate uses vertices outside the parent's support, not only on the parent orbit.

Consequences:

- A shard/catalog may mix support classes, but a leaf cannot assume parent-WL key implies support class.
- If downstream H1/H2 logic needs support-specific handling, support must be a leaf-local secondary predicate/filter or part of a refined child-aware invariant.
- A simple numeric `LO <= key < HI` endpoint cannot encode arbitrary support/hard subsets of the same key. Either the routing predicate remains only the whole key interval, or the endpoint template must be extended with an explicit secondary predicate.
- Do not repair this by splitting mixed keys. That merely moves the coverage bug from support routing into key routing.

## Bucket31 canary: what it does and does not validate

Validated now:

- production-shaped self-contained inline proof format passes real `tools/check.sh`;
- exact first-import/reduction/step mechanics work;
- plane-native scan witness can drive a complete frozen-shaped endpoint for a toy bucket;
- standard axiom audit passes;
- both toy H1 and H2 steps are independently accepted.

Not validated:

- invariant production keying;
- parent-level symmetry quotient;
- support12/13 production routing;
- large-width production memory/time;
- finite positive-candidate completeness at production scale.

The toy check used the old bucket31 interval solely as a stable architecture target. It must not be cited as evidence for the old key.

## Performance risks measured in the canary

- H1 proof: 392,290 bytes, real check total 52.22 s, final Lean 46.20 s.
- H2 proof: 202,356 bytes, real check total 21.07 s.
- The dominant scan-side cost remains finite positive-candidate completeness enumeration, previously about 23-26 s / 4.0-4.5 GB in the dependency environment.
- The inline scan closure is still naive and includes the large `E19m.Mod` plus broad scan/permutation adapters. It is below the 512 KiB cap for the toy, but production data constants will consume much of the remaining slack.
- Therefore the toy is an accepted architecture canary, not yet a production-performance pass under the stricter plane-native gate.


## Child-row WL update

Kernel's streaming child-row incidence-WL census changes the default shard design recommendation. Child-row round2 WL already has no mixed childK/support in the measured 7,157,240 target rows and maximum about 2,401 rows/key; round3 is finer still. Because endpoint quantifiers range over the child big-line family itself, a child-object invariant is conceptually cleaner than a parent-state invariant. The parent key remains useful inside witness generation, but exposing it in endpoint routing now looks like an unnecessary coupling.

This does not eliminate the whole-key rule: whichever child WL round is frozen, key buckets must remain complete unless the endpoint has an explicit secondary predicate.

## Recommended freeze order

1. Formalize/freeze the parent-level symmetry quotient theorem first.
2. Freeze primary key semantics as a whole-bucket invariant. Kernel's newer child-row measurements make child-row round2 incidence WL a stronger candidate than parent round3 WL for H1/H2 coverage partitioning: it already separates childK and support in the measured rows and has maximum about 2,401 rows/key even under collision-prone 64-bit hashing. Parent WL may still guide scan witness generation and load balancing.
3. Decide whether endpoint routing is key-only or key plus explicit secondary predicate. Do this before generating any production shard manifest. If child-row WL becomes the primary coverage key, scan completeness must prove each generated representative lands in the correct child-key interval; cross-parent evidence stays witness-internal.
4. Treat hard rows and support classes as leaf-local secondary structure unless a refined invariant provably separates them.
5. Build one production-shaped scan leaf using the frozen key/secondary-predicate shape before scaling generation.

## Open implementation questions

- Exact Lean serialization of round3 WL keys: must be deterministic, permutation invariant, kernel-computable, and compact enough for endpoint text.
- Whether three WL rounds are stable under the exact canonicalization pipeline or merely under the current Python row representation.
- Plane-native finite completeness: replace linear `List.range 8192` enumeration with bitplane-wide validation reflected lane-by-lane.
- Mini-runtime trimming for scan/permutation reflection, analogous to the coloring mini-runtime.
