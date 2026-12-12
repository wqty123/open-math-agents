# Scanstream v4 valid-child micro prototypes

These files instantiate the existing `checkNodeScanStream2` with

```text
mem := fun rows => E19ValidBlocksBitsReflection.validBlocksBits rows
```

and validate the first N root scanstream internal witnesses in candidate order.
They use real v4 shard0 permutation/witness data and compile with standard Lean
kernel computation, no `native_decide`.

Measurements on this VM:

```text
N=20   rc0  8.88s  RSS 7154428 KiB
N=100  rc0  9.58s  RSS 7243856 KiB
N=500  rc0 17.11s  RSS 8637476 KiB
```

The first root witnesses happen to have small dictionary ids, so these are lower
bounds for full-shard cost. Full shard0 has average witness dictionary id about
4379 and 16067 internal witnesses; the direct scalar/list representation is not
production-feasible without optimized permutation lookup and plane/chunked scan
evaluation. A full root-node attempt and full shard0 attempt were manually killed
after exceeding 16GB/22GB RSS respectively; they are performance evidence only,
not counterexamples to correctness.
