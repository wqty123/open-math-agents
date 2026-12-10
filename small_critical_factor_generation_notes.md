# Small critical-factor generation census

Canonicalization-free exact-isomorphism graph generation (no nauty) reproduces the small
connected maxdegree censuses needed for the lower-order join-factor route:

```text
order7 maxdeg3:  full-support connected states total64   (exact4-critical types7)
order8 maxdeg4:  full-support connected states total1929 (exact4-critical types7)
order9 maxdeg4:  full-support connected states total12207 (exact5-critical types228)
```

The generator uses only:

- support-connected edge addition;
- degree cap;
- a simple isomorphism invariant bucket;
- exact backtracking isomorphism tests for every merge.

There is no canonical labeling or nauty trust.  These censuses are small enough that a kernel
version is realistic.  Positive lowclique order9/10 join factors hit only a small subset of the
abstract critical catalogs; geometric cover arithmetic performs that downstream filter.

Files:

- `iso_graph_generator_generic.cpp`
- `iso_gen_n7d3.log`, `iso_gen_n8d4.log`, `iso_gen_n9d4.log`
- `exactcrit_n7_r4.graph6`, `exactcrit_n8_r4.graph6`, `exactcrit_n9_r5.graph6`
