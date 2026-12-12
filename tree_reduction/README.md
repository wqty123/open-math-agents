# Erdos19 dense H4 reduction tree — mother session production (2026-12-13)

Complete reduction forest over the 585 coloring_prod_cap12288 shard boundaries.
All node shapes compile-validated rc0 in real production form; lint max H-body 1917/2000 chars.

## Layout
- ADAPTER_supp12/13.lean — top adapters (.H4.R2.H1.R1 / .H4.R2.H2.R1): key-conditional
  endpoints of the 2 top roots -> verbatim .H4.R2.H1/.H2. Fully self-contained:
  exists_maxcard/Mmax/minWitness chain + keybound_generic inline (support<=13/card<=11
  arithmetic). NO open-top needed — all ranges closed [lo,hi).
- supp12/ 31 merge nodes, supp13/ 164 merge nodes — mostly 4-ary.
  Filename = exact OMA reduction step. Merge = pure key-range case-split + catalog union.
- leaf_endpoints/<step underscored>.txt — exact endpoint text each leaf must prove.
- leaf_manifest.json — step -> {support, lo, hi, ordinal_offset, rows, endpoint_file}.

## Leaf contract
Leaf proof at proofs/<step>.lean proves its endpoint txt verbatim:
exists T, members valid+dense+colored, coverage conditional on minparent key in [lo,hi).
Scan/ancestor-closure evidence internal to leaf. Endpoint key lambda = modpoly-r3-w64,
identical across all files. Parenthesize coloring conjuncts (the and-absorption trap).
