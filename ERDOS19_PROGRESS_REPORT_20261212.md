# Erdos19 progress report — 2026-12-12

## Bottom line

Erdos19 is **not yet proved**. There has been substantial progress in the exact
certificate data layer and semantic reflection architecture, but there is still
no end-to-end production proof shard passing the final reduction target and
`tools/check.sh`.

The most important recent development is that the coloring-certificate existence
problem now appears to be solved as finite data: all 7,157,240 canonical target
rows have validated compact cyclic color certificates. The remaining central
risk is productionizing scan/catalog membership and plane-native computation
under the lint, file-size, memory, and time gates.

## 1. Top-level architecture

The current intended root is `.H4.R2.H1.R1`:

- H1 is a single existential catalog witness carrying root membership, scan
  closure, and per-representative dense-support12 completion coloring.
- H2 is deletion induction.
- Parent buckets must be partitioned by parent row family, not merely successor
  union. Kernel reports `scanClosed_union_of_parentBuckets` proved in the mother
  session, but the final updated `closureglue.lean` and exact `.H4.R2.H1.R1`
  source have not yet been independently audited here.

This means the top-level design is much clearer than before, but the final
byte-accurate reduction interface remains unavailable locally and therefore
unverified.

## 2. Independently verified mathematical/reflection artifacts

Already compiled in strict isolated environments and checked for the desired
axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Full 165-module dense enumeration dependency closure rebuilt successfully;
  final dense enumeration theorems are axiom-clean.
- Scan bitplane reflection, rows-as-keys micro stream, and coloring bitplane
  reflection can coexist in one namespace environment.
- `ScanInsertionOK ↔ SIScanInsertionOK` adapter proved.
- `fixedCompletionSlots` with zero slots removed exactly equals the original
  `completeBlocks` ordering.
- `BitplaneMod13.val4_mod13AddVec` compiles and is axiom-clean. This is the
  plane-wise modular-addition primitive needed for cyclic pair colors.
- `BPDerivedLane0` independently compiles; derived fixed-pair object planes are
  semantically connected to `completeBlocks`.
- A new pure-Nat extraction bridge was proved:

  ```text
  scatterBitPlane lv lane = encode (laneLineC lv lane)
  ```

  for 13-plane object rows. This is the correct semantic-edge representation:
  pure Nat in computation, with `Finset` only in abstract logic.

These are important infrastructure results, not the final Erdos19 proof.

## 3. Coloring certificates: major data milestone

### Full coverage

A direct search over all canonical target rows found cyclic certificates for
every row:

```text
target cyclic tested  7,157,240
found                 7,157,240
fail                            0
maxperm                       962
meanperm                   22.2858
```

An independent validator checked the generated certificates directly:

```text
validated target rows 7,157,240 bad 0
```

The validator checks permutation validity, big-line color collisions, and the
modular uncovered-pair condition.

### Compact production encoding

The ranked production-format artifact is:

```text
target_color_certificates_ranked_u64.bin
7,157,240 rows × one u64 per row
bits 0..8: ranked permutation id
bits 9..:  4-bit big-line colors
maximum used width: 53 bits
sha256: d32ad2013ab01be65db0a86bc1b788418f8a06960aa8af348b9c07e5057dbc96
```

The ranked permutation catalog has only 475 entries:

```text
ranked_cyclic_perms_u64.bin
475 × u64, each containing 13 permutation nibbles
sha256: dd977646b3f06f389ca8bc8ff501cb1a64af32467d61e3f845d9310675cf9733
```

The final u64 encoding itself was validated with zero failures.

### Compatibility with existing explicit certificates

For all 1000 rows in the canonical scale sample, expanding the compact format
reproduces the existing explicit active-packed union certificates exactly,
nibble-for-nibble:

```text
exact color match: 1000 / 1000
```

Thus the compact format is not a new mathematical coloring construction. It is
a compressed encoding of the same certificates.

### Important audit correction

The original terminal-edge validator mistakenly treated “uncovered pair” as
“pair disjoint from all big rows.” The correct condition is that no big row
contains both pair vertices. After fixing this, the older 10,110,033
terminal-edge certificates still validate with zero failures.

However, exact row-content matching shows that those terminal-edge rows cover
only 4,404,033 of the 7,157,240 target rows. That is why direct target-row
certificates were necessary.

## 4. Payload consequences

The compact certificate format is small enough for realistic bitplane shards:

- about 53 bits per row worst case;
- about 28KiB binary information for 4096 rows;
- roughly 70-80KiB as hexadecimal Lean literals for 4096 rows;
- ranked permutation catalog roughly 8-10KiB as hexadecimal source.

This is a major improvement over explicit active-packed color certificates,
which average about 223 bits/row.

File size is therefore no longer the dominant coloring obstacle. Constructor
and reflection cost are.

## 5. Scan/catalog provenance audit

Exact row-content coverage in the internal scan populations is:

```text
target rows:                            7,157,240
internal eligible nodes exact matches:    912,370
dense terminal-edge rows exact matches: 4,404,033
overlap:                                        0
union exact matches:                    5,316,403
missing exact matches:                  1,840,837
```

This is not automatically a scan coverage failure. SS01 deliberately uses
type1/type2 permutation-reference edges, so many rows are represented through
permutation images rather than exact unpermuted row content.

The important conclusion is that production catalog membership cannot be a
simple exact-row table lookup over internal/terminal rows. It must formally
implement or reflect permutation/reference semantics.

Useful fact: target rows are strictly ordered by `tno = 0..7157239`, so the
ranked color certificate array can be indexed directly by `tno`.

## 6. Current hard production gate

The technical advisor's canary requirements are now the correct gate:

1. no per-lane concrete `Finset`, `insert`, or `Fin.mk` in kernel computation;
2. all legality, collision, duplicate, equality, and membership checks
   plane-wise;
3. independent chunk lemmas for 512-1024 lanes;
4. 32-row constructor sample below 2s/1.2GB;
5. 512-lane peak memory at most about 2GB and sublinear time scaling.

Existing semantic prototypes do **not** meet this gate. `BPDerivedLane0` is
correct but far too slow because the reflection path still exposes typed/lane
alignment costs. The new pure-Nat extraction bridge and `BitplaneMod13` are
only primitives; the production endpoint is not built yet.

## 7. What remains before Erdos19 can honestly be claimed close

Critical missing pieces, in order:

1. Final `.H4.R2.H1.R1` / `closureglue.lean` source and exact `OMA.solution`
   target must be uploaded and audited byte-for-byte.
2. Parent-bucket partitioning and scan union coverage must be independently
   checked against the real stream/catalog data.
3. Catalog membership must handle permutation/reference semantics plane-natively.
4. Compact color certificates must be expanded plane-natively:
   permutation catalog mux, big colors, modular pair colors, active/inactive
   fixed slots.
5. Scan stream recursion must use bitplanes/chunked lemmas; scalar stream
   recursion is conclusively nonviable.
6. A real canary shard must pass the technical-advisor performance gate.
7. Only then can many shards be generated and run under the real CI/checker.

## 8. Assessment

The project has moved forward substantially:

- coloring certificate existence: essentially solved as validated finite data;
- coloring payload: dramatically reduced and production-plausible;
- reflection primitives: increasingly aligned with the required plane-native
  architecture;
- scan/catalog semantics: still the largest unresolved risk;
- end-to-end production proof: not yet close enough to claim completion.

So the accurate status is: **major de-risking, not near-final proof**. The next
decisive milestone is one real parent-bucket shard that combines scan,
membership, and coloring and passes the final lint/checker pipeline.
