# Scanstream v4 shard0 payload canaries

Measured with Lean 4.33.1 and the production combined source path.

`ScanStreamV4Shard0PayloadCanary.lean` (236,123 bytes) contains the complete worst
v4 shard payload extraction layer: row/witness bitplanes, scan-node metadata,
64-entry bitpacked permutation blocks, balanced block selector, extraction functions,
spot checks, but no all-permutation validation theorem. It compiles rc0 in
9.41s/RSS7165084KiB.

`ScanStreamV4Shard0PayloadConstValidationCanary.lean` (237,002 bytes) adds a
constant-time bit-sliced scalar permutation validation loop over all 8,159 dictionary
entries. It compiles rc0 but costs 60.37s/RSS13636784KiB. The earlier 13-step dynamic
scalar loop cost 55.00s/RSS13405040KiB. Thus scalar per-entry validation is not
production-viable even when constant-time; validation must be batched/bitplane-native
or shared at a global layer.

`gen_scanstream_v4_payload_canary.py` is the generator. It currently emits the
constant-validation variant; removing the final validation theorem gives the
extraction-only variant.
