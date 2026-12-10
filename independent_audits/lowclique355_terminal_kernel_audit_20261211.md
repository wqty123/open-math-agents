# Lowclique 355 terminal witness/kernel audit (2026-12-11)

## Canonical data consistency

R1's normalized package was independently cross-checked here:

- `lowclique_roundrobin_normalized.jsonl`: 355 rows, 355 distinct canonical mask vectors.
- Categories: 149 order11 critical + 91 order10 critical + 1 order9 critical + 62 order11 one-triple extension + 52 order10 one-triple extension.
- The union of the 241 critical witness masks and the 114 canonical extension witness masks is exactly the 355 normalized rows: no overlap, no missing, no extras.
- `lowclique_oneTripleExtension_canonical_keys.txt` exactly matches the 114 canonical extension witness masks.
- `lowclique355_canonical_keys.txt` exactly matches all normalized row masks.

## Kernel certificates

- 241 critical rows are kernel-certified in `Order9RoundRobinCertificates.lean`, `Order10RoundRobinCertificates.lean`, and `Order11RoundRobinCertificates.lean`.
- 114 canonical one-extension rows are kernel-certified in `LowcliqueExtensionRoundRobinCertificates.lean`; independently recompiled here rc0. `lowcliqueExtension_all_termRowOK` uses `decide +kernel` and prints only `[propext]`; row soundness is within `[propext, Classical.choice, Quot.sound]`.
- `LowcliqueExtensionRoundRobinH4Interface.color_of_lowcliqueExtension_certified_row_reached` independently recompiled rc0/clean axioms, closing post-classification transport for extension rows.

## Status

The terminal constructive half for all 355 canonical lowclique rows is now kernel-checked and has upstream transport interfaces. Remaining gaps are canonical completeness/classification kernelization and the master upstream case split that maps an arbitrary terminal large-block family to one of these canonical row catalogs.

## Unified transport layer

`Lowclique355RoundRobinCertificates.lean` defines `IsLowclique355Row` as membership in one of the four already kernel-checked catalogs and proves `colored_of_mem_lowclique355Rows` rc0/clean. `Lowclique355RoundRobinH4Interface.color_of_lowclique355_certified_row_reached` gives one post-classification endpoint for all355 rows. Both independently compiled rc0 and print only `[propext, Classical.choice, Quot.sound]` for the endpoint.
