# Memoized scan-row reconstruction prototype

Naive recursive scalar reconstruction of scan rows is not production-viable: kernel
measurements on shard584 were 6.68s/6.86GB for 20 rows, 9.69s/7.24GB for 100 rows,
22.44s/9.04GB for 500 rows, and the full 7,567-row run reached 169s/29.5GB before
being killed.

This prototype instead emits a topological instruction stream `(child,parent,candidate)`
and evaluates it once with a fixed-depth persistent binary store. Each child row is
constructed from the already stored parent row, so ancestor chains are not re-expanded.

Measured with lightweight `E19m.TerminalCompute` imports:

```text
unpacked instruction list:
 1,000 states:  rc0  2.30s RSS 801784KiB, source 20488B
10,000 states:  rc0 31.71s RSS2186996KiB, source 205203B
50,000 states:  rc0 270.15s RSS8310776KiB, source 1099096B

packed instruction bitstream:
10,000 states:  rc0 15.98s RSS1609524KiB, source 88304B
50,000 states:  rc0 95.71s RSS5119328KiB, source 463453B
```

The packed stream makes the child index implicit in instruction order and bitpacks the
parent id and candidate mask. The 10,000-state test performs the full fold and validates
several exact reconstructed rows; the 50,000-state test performs the corresponding full
fold. These measurements do not include the roughly 7GB Mathlib/semantic import baseline
or bitplane semantic reflection. Those remain production work.

Important caveats:

1. The prototype covers type0 definitional generation only; type1/type2 orbit/reference
   scan closure is separate scanstream evidence.
2. Early states are shallower than terminal rows, so insertion cost will rise modestly
   for high-k states but remains bounded by row length at most 11.
3. It is not yet established how much `memoRows` evaluation is shared across separate
   theorems/files. Production should validate all needed rows in one kernel pass or
   structure the certificate so sharing is explicit.
