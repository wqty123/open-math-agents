# Scanstream v4 maximum-payload canary

`ScanInternalV4Shard0Canary.lean` embeds shard0 of `packed_scan_internal_nodes_cap16384_v4`, the maximum estimated direct-literal shard.

Measured standalone compile with the production Lean environment:

```text
source bytes 235696
scan nodes 20
permutation dictionary entries 8159
internal witnesses 16067
witness bitwidth 13
parent line entries 53
row limbs 11
witness limbs 3264
verdict rc0
time 7.35s
peak RSS 3784236 KiB
```

The file validates packed bitstream extraction at first/middle/last row and witness positions using kernel computation. It is a payload/parser feasibility canary, not yet the semantic scanstream checker.
