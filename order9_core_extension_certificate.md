# Order-9 core/extension finite certificate

There are two exact-critical abstract complement types, represented by graph6 strings
`H??_g[w` and `H@GO_[M`.  The exact-cover audit enumerates all size2–5 cliques and every
labeled capacity assignment allowed by cost≤23.  No canonicalization is soundness-critical:
capacity positions are enumerated explicitly, and support is invariant under relabeling.

Exact-cover audit:

```text
type H??_g[w (G edges27, candidate cliques86)
all3 cost18: 0 covers
one4 cost21: 6 labeled covers, q=10, support=11

type H@GO_[M (G edges26, candidate cliques82)
all3 cost18: 0 covers
one4 cost21: 4 labeled covers, q=9, support=12
```

Thus all geometric order-9 critical cores have cost21.  Since terminal cost≤23, the only
possible nonzero extension is one added triple (cost2).  Fixed-universe brute force over all
C(13,3) triples gives:

```text
support11 core key 15 580 1160 2113 2178 2568 3076 5632 6400:
60 valid labeled extensions; extension support 12:50, 13:10

support12 core key 15 648 1156 2081 2114 2564 3080 5632 6400:
76 valid labeled extensions; extension support 12:41, 13:35
```

The support12 core is also the sole direct full-m9 terminal candidate; the support11 core has no
direct terminal leaf because its support is below12.  Extension triples creating a shadow K6 are
excluded only because those belong to the high-clique branch, not because they are invalid.

The extension witness data are in `extension_cert_realization.jsonl`; verifier result:
`cores7 extensions416 bad0` across all low-cost cores.
