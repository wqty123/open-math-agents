# Highclique terminal closure structural audit (2026-12-11)

## Scope

Audited artifact: `highclique_proofcert_full.tar.gz`, sha256
`a2c4b201c9d2f6a2566f411320ef6b160e604f995f88be9e8257b34f78524096`
for the current full-artifact attachment supplied by the kernel/proofcert session (local extraction at
`/tmp/highfullfinal`). The source tree contains 1,213 Lean files: 1,212 under `E19m/` plus the
top-level `E19m.lean`.

## Mechanical scan

A scan of all 1,213 extracted `.lean` files found zero occurrences of:

- `sorry`
- `native_decide`
- top-level `axiom`
- `macro`
- `notation`

This agrees with the proofcert session's report. This is a source-scan audit, not a full rebuild of
all 1,211 modules.

## Endpoint semantics audited

The important final endpoint is:

```lean
E19HighcliqueAnchorCertificate.clique_core_colorable_certified
```

It concludes `CoverProperColoring L` from natural geometric inputs: the six-block clique core is
contained in the large-block filter, ambient large blocks have sizes 3–5, true pair-cost is at most
23, support is exactly `T` with `12 ≤ T`, every pair of core blocks intersects, all ambient blocks
have size at least 2, and the family is linear. Since the point universe is `Fin 13`, the support
hypothesis plus `12 ≤ T` restricts to the intended exact-support cases `T=12` or `T=13`.

The terminal packaging in `HighcliqueTerminalEnumerationCertified.lean` uses a finite tagged union
of core/target terminal certificates. It correctly splits each possible canonical core index with
`fin_cases`; the three absent core/target pairs are closed by arithmetic vacuity (`(13,12)`,
`(3,13)`, `(10,13)`), not by omitted cases.

## Compatibility-patch audit

The census transport patch introduces:

```lean
def coreCanonicalBlocks (ci : Fin 15) (j : Fin 6) : Finset (Fin 13) :=
  canonicalCoreBlocks ci j
```

and then applies the already compiled `clique_core_transport_of_exact_support` endpoint. The use of
`ρ.symm j` and the subsequent `change`/`simpa` step are directionally consistent: the transported
canonical core block at original label `j` is obtained by looking up the relabelled block at
`ρ.symm j`. No extra hypothesis or semantic weakening is introduced by this alias.

## Caveats

- I did not rebuild the complete 1,211-file import closure locally; the kernel session reports the
  capstone `HighcliqueTerminalEnumerationCertified.lean` rc0 in 6.1s/7.3GB with clean axioms.
- The audit is structural and source-level. It confirms the endpoint packaging and scans for
  forbidden proof bypasses, but does not independently reproduce every terminal enumeration row.
- `CoverProperColoring L` is a cover-coloring endpoint, not by itself the final Erdos19 root
  statement; upstream integration still has to instantiate its geometric hypotheses and connect it
  to the reduction tree.
