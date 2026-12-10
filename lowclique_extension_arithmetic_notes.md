# Low-clique extension arithmetic notes

Block cost is cost(s)=binom(s,2)-1, so a size3 block costs2, a quad5, and a size5 block9.
Terminal cost cap is23. Every additional large block has cost at least2.

Observed exact-critical core costs:

- d8: cost22 or23; no extension is possible, and neither witness has terminal support12/13.
  Hence d8 contributes no terminal rows.
- d9: cost21; at most one additional triple is possible.
- d10 all-triple: cost20; at most one additional triple is possible.
- d10 one-quad: cost23; no extension is possible.
- d11 all-triple: cost22; no extension is possible.

Consequently the terminal closure splits into:

1. cost22/23 cores already having support12/13:
   - d10 one-quad: 55 signature witnesses (40 support12 + 15 support13)
   - d11 connected: 138 signature witnesses (83 support12 + 55 support13)
   - d11 disconnected: 6 signature witnesses (4 support12 + 2 support13)

2. one-triple extensions of cost20/21 cores:
   - two d9 witnesses
   - five d10 all-triple witnesses

The extension certificate `extension_cert.jsonl` records, for each of these seven core
witnesses, every labeled triple on the 13-point universe that is linearly compatible with
the core, introduces no shadow K6, and raises/maintains total support in {12,13}.
Independent brute-force verification gives:

  cores: 7
  total valid labeled extensions: 416
  bad: 0

The file is only about 4.7KB uncompressed. Since actual embeddings can be relabeled to the
fixed witness universe, exhaustive labeled triple enumeration over that universe is complete
up to isomorphism. Kernel verification can therefore be a small finite check rather than a
search proof.

## Signature completeness caveat

The terminal/extension split above assumes all arithmetic signatures are scanned. Modes with
lower cost (d8 all3/one4 and d9 all3) were omitted from an earlier summary only because they do
not occur in the catalog; independent scans give zero geometric positives, so the conclusion is
unchanged. A formal certificate should include those zero-scan results explicitly.

## Realization-level semantic clarifications

1. The seven low-cost cores have no direct terminal leaves in the terminal layer because every
   one has a nonempty valid one-triple extension list; any terminal occurrence is therefore
   analyzed through those extensions.
2. Excluding extension triples that create a shadow K6 is a branch split, not a claim that
   such configurations are invalid: those configurations belong to the high-clique H1 branch.

## Critical coordinate-alignment correction

`extension_cert_realization.jsonl` mixed coordinate systems: `key` is canonical, but the
original `extensions` were enumerated in the witness-cover labeling.  The canonical full
configuration count is invariant and the raw mathematical content was correct, but pairing
`key` directly with those unaligned masks is invalid.

Use `extension_cert_aligned.jsonl` instead.  It contains:

- `coreblocks`: the canonical core block list, exactly matching `key`;
- `extensions`: extension triples transported into canonical core coordinates;
- `witness_extensions`: original witness-label triples, retained only for audit.

Verification: `cores7 extensions416 bad0` in both coordinate systems.  Canonicalizing all
aligned core+extension configurations gives exactly `114` unique terminal noncritical states,
matching the independent exact-iso audit.  Naively combining the canonical key with the old
unaligned masks gives a spurious count and must not be used.
