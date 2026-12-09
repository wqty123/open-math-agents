# Strict modular-factor MAF witness format

Input canonical line format:

```text
<m> <supportMaskHex> <blockMask_1> ... <blockMask_m>
```

Each block mask is a 13-bit vertex mask. Large blocks have size 3–5 and are pairwise pair-disjoint.

Witness line format produced by `test_factor_export.cpp`:

```text
<k> <color_1> ... <color_m> <factor_1> ... <factor_k>
```

For all exact5 canonical candidates tested, `k=5`.

Meaning:

1. `color_i in [0,k)` is the large-block color of block `i`; intersecting large blocks must differ.
2. The public K13 round-robin near-factorization has 13 factors indexed `r=0..12`. Factor `r` contains the six pairs `{(r+i) mod 13, (r-i) mod 13}` for `i=1..6`. This is the same unlabeled factorization as sum coloring `(u+v) mod 13`, up to factor relabeling because these pairs have sum `2r`.
3. For color `c`, use factor `factor_c`. From that fixed matching, select every edge `e` that is an uncovered pair (not inside any large block) and whose endpoints both avoid the union of large blocks colored `c`.
4. The validator requires every selected edge to be a core pair edge, checks per-color matching, endpoint/color compatibility, degree `k+residual(v)<=13`, and acyclicity of the residual graph induced by saturated vertices (`k+residual(v)=13`).
5. Thus for k=5 the degree cap is residual≤8, and equality/saturated means residual=8. “Strict” here means validation against the peeled critical core and the Lean forest condition; it does not mean residual≤7.

Compression: because color labels are arbitrary, the ordered factor assignment can be canonicalized to a 5-subset of the 13 factors. A generic exact5 terminal payload is therefore at most `3m` bits for colors plus 11 bits for the factor subset (`C(13,5)=1287 < 2^11`), assuming block masks are implicit in the canonical leaf. If fixed factors suffice after joint recoloring, the 11 bits can be reduced or eliminated.
