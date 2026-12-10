# Order9/order10 round-robin kernel-certificate audit (2026-12-11)

## External data audit

- order9 witness sha256 `f6aa631a7991f209211334a5b2a318d41be0cbf71029fc1cee5a4455f497ab5d`: 1 row.
- order10 witness sha256 `f1a597fd62ad70d379d398f312f6865800bf81cd2f860a9b63412d725e5b1307`: 91 rows, all mask vectors distinct.
- Independent semantic validation: zero coloring collisions. Order9 row has 48 pair blocks, `|L|=57`, support12, cost21, sizes eight triples + one quad. Order10 rows split as 89 one-quad cost23/`|L|=55` rows and 2 all-triple cost20/`|L|=58` rows; support counts total 64 support12 and 27 support13.
- Independent bit-level proofcert simulation: all rows pass the exact `termRowOK 13` logic after 5-bit packing.

## Kernel certificate audit

`Order9RoundRobinCertificates.lean` and `Order10RoundRobinCertificates.lean` compile rc0. Each proves
`all_termRowOK` with `decide +kernel`; `colored_of_mem_rows` then gives proper 13-colorings on all
eligible blocks through `termRow_sound`. Printed axioms are within `[propext, Classical.choice, Quot.sound]`.

## Caveat

These are terminal certificates for the catalogued order9/order10 large-block representatives.
Unlike order11, cost slack can permit limited extra large blocks outside the critical core, so upstream use
still requires both canonical classification and an extra-block/extension analysis. Arithmetic now formalized in
`Order8LowcliqueH4Bridge`: no size5+ blocks for core order≥9; order10 has at most one extra large block;
order9 at most two. Post-classification transport is closed by
`Order9Order10RoundRobinH4Interface` (rc0/clean axioms): row membership plus exact vertex-relabelled
large-family equality yields the upstream full-family proper 13-coloring.
