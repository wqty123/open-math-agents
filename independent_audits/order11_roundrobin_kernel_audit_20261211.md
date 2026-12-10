# Order11 round-robin constructive-certificate audit (2026-12-11)

## External data audit

- Input `order11_roundrobin_witnesses.jsonl`: sha256 `ff62d18d48b8e9ef45c4a2cd9dde1034c7421a6db582eb73ca9ab475654cac13`.
- 149 rows, 149 distinct large-block mask vectors; maximum first-hit template index 759.
- Independent Python validation: zero coloring collisions. Every row reconstructs 45 pair blocks,
  hence `|L|=11+45=56`; every row has cost22; support12 in 88 rows and support13 in 61 rows.
- Independent backtracking validation: all 149 large-block intersection graphs have chromatic
  number 6, and every one of the 11 vertex deletions is 5-colorable. They are genuine order-11
  five-critical realizations, not spurious geometric samples.

## Kernel certificate audit

`Order11RoundRobinCertificates.lean` packs the witness permutations and large-block colors into
the existing proofcert type0 format and proves:

- `order11_all_termRowOK`: all 149 rows pass `termRowOK 13` using `decide +kernel` (no native evaluation);
- `colored_of_mem_order11Rows`: every listed row has a proper 13-coloring on all eligible blocks,
  including the uncovered pair completion, via the already verified `termRow_sound` bridge.

Local compile: `lake env lean -o ... Order11RoundRobinCertificates.lean` returned rc0.
Printed axioms are within `[propext, Classical.choice, Quot.sound]` (`order11_all_termRowOK` only `propext`).

## Remaining semantic gap

This artifact closes the terminal constructive half for the 149 canonical order-11 representatives.
It does not yet prove completeness/canonical classification of an arbitrary order-11 critical large-block
core as one of these rows. The final post-classification transport is now closed:
`Order11RoundRobinH4Interface.color_of_order11_certified_row_reached` (rc0/clean axioms) turns any
vertex-relabelled copy of a certified row into the upstream proper 13-coloring of the full family,
including pair blocks. Cost arithmetic in `Order8LowcliqueH4Bridge` has also been sharpened:
for a card-eleven core under cost23, every core block is a triple and `largeBlocks L = C` exactly
(`largeBlock_card_eq_three_of_card11_core_cost23`, `largeBlocks_eq_of_card11_core_cost23`, both rc0/clean).
Thus order11 has no extra-large-block extension problem; only canonical row classification remains.
