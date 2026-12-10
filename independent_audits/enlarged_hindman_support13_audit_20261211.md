# Support13 high-pair constructive lane audit (2026-12-11)

## 1. Support-split architecture

`FiniteH4SupportSplitIntegration` is mathematically the right architecture and should replace or sharpen the original three-endpoint master integration.  In support 12 there is exactly one vertex outside the large-block support; completeness forces all twelve of its incident lines to be pair lines.  Thus the whole support-12 case is exactly a one-point extension of the induced completed linear space on the other twelve points, independent of whether the large-block intersection graph is highclique, lowclique-critical, or five-colorable.

Consequences:

- `HindmanSupport12Endpoint` is broad but natural: it is precisely the support-12 one-point-extension theorem needed.
- Highclique and lowclique enumeration can indeed be restricted to support 13.
- The high-pair constructive lane can also be restricted to support 13.

Important sharpening recommendation: the high-pair endpoint should include explicit five-colorability of the large-block intersection graph.  This is available in the actual branch by using `exists_pairDegree_ge_eight_of_fiveColorable_of_not_h4Packaged` rather than the non-exclusive critical/high-pair disjunction.  Without this sharpening the endpoint also covers non-five-colorable cases already handled by the critical/enumeration lane, making the constructive task unnecessarily broad.

## 2. New Lean artifact: one enlarged line in Hindman extension

New file: `/home/ubuntu/HindmanEnlargedLineExtension.lean`

- sha256: `bcdeb08daa6a6be568aa65bc1725c602f678784881ea49388925d55a9b9850f2`
- direct compile: rc0
- `-o .tmp_ectr_modules/HindmanEnlargedLineExtension.olean`: rc0
- axioms: `[propext, Classical.choice, Quot.sound]`
- no sorry/native_decide/added axioms

Main theorem:

```lean
exists_coloring_hindmanEnlargedLineExtension
```

It extends Hindman's color shift to the case where one distinguished residual line `A0` is enlarged by the new point, while all other new-point incidences are pair lines.  The crucial side condition is

```lean
shiftColor n A0 (f A0) = n
```

so the enlarged line receives the new top color, while all star-pair colors remain below `n`.

Helper lemmas show that this side condition is exactly satisfied when the distinguished residual line has high color zero; with positive one-based positions, nonempty lines are automatically high/not-low at zero.  Thus the certificate-side condition is simply:

> the distinguished residual line is assigned color `0` in a split coloring.

Correction to an earlier draft idea: alignment with `x-1` for a point `x` inside the distinguished line is impossible, by the already proved `shiftColor_ne_pred_of_mem`.  More generally, every non-top shifted color is necessarily a star color outside the line, so an enlarged line must shift to the new top color.  This also explains a hard limitation for r2: two enlarged triple lines would both need the unique top color but intersect at the new point.  Hence the enlarged-Hindman route is intrinsically an r1 route, not an r2 route.

## 3. CSP evidence for the r1 support13 route

Script: `/home/ubuntu/test_enlarged_split_randomfallback.py`

For each support13 row with an r1 high-pair vertex `v` in a large block `B`, I deleted `v`, treated `B\{v}` as the distinguished residual line, completed the residual twelve-point space, and solved the split-coloring CSP with the distinguished line forced to color `0`.  Rotations were tried first, with up to thirty random permutations as fallback.

Random-sample results, 200 rows sampled per depth where available:

| depth | tested | rotation success | final success | unresolved |
|---:|---:|---:|---:|---:|
| 6 | 200 | 198 | 200 | 0 |
| 7 | 200 | 199 | 200 | 0 |
| 8 | 200 | 197 | 200 | 0 |
| 9 | 199 | 199 | 199 | 0 |
| 10 | 188 | 184 | 188 | 0 |
| 11 | 180 | 178 | 180 | 0 |

Total: **1165/1165 r1 samples certified experimentally**, with zero unresolved rows.  These are not kernel certificates and the sample is not exhaustive, but the success rate strongly supports the reduced certificate format:

> residual twelve-point ordering/permutation + split colors for all residual completion lines, with the distinguished line constrained to color zero.

This is exactly the input shape needed by `exists_coloring_hindmanEnlargedLineExtension`.

## 4. r1 versus r2 distribution in support13 canonical rows

Exact scan of the local canonical `allrows_K5_d6..d11` files:

| depth | support13 rows | has r1 high-pair | r2-only |
|---:|---:|---:|---:|
| 6 | 3,843 | 3,843 | 0 |
| 7 | 30,083 | 30,083 | 0 |
| 8 | 174,802 | 174,767 | 35 |
| 9 | 395,149 | 394,004 | 1,145 |
| 10 | 3,054,380 | 2,933,307 | 121,073 |
| 11 | 2,375,832 | 2,144,226 | 231,606 |
| total | 6,034,089 | 5,680,230 | 353,859 |

Thus r1 is dominant but r2-only is not negligible in depths 10/11.

However r2-only has maximum pair-degree exactly eight.  If the large-block graph were four-colorable, the packaged H4 coloring witness would exist (`4+8+1≤13`).  Therefore, in the exact negative-H4/colorable lane, relevant r2-only rows are forced to be exactly five-chromatic.  Exact scan of r2-only rows:

| depth | r2-only total | chi5 | chi6+ |
|---:|---:|---:|---:|
| 8 | 35 | 0 | 0 |
| 9 | 1,145 | 5 | 0 |
| 10 | 121,073 | 6,254 | 23 chi6 |
| 11 | 231,606 | 28,955 | 205 chi6 + 1 chi7 anomaly in the quick classifier |

The chi7 singleton should be rechecked; it is likely a classifier boundary artifact or a genuinely non-five-colorable row irrelevant to the sharpened colorable endpoint.

After the negative-H4 filter, the genuinely colorable r2-only lane is therefore roughly **35,214 exact-five-chromatic rows** (plus non-five-colorable rows belonging to the critical lane).  This is a much smaller terminal population than the millions of r1 rows and may be appropriate for a separate finite certificate lane.

## 5. Parent-compression caveat

I tested whether deleting the r1 high-pair vertex compresses many support13 rows into a small census of residual parent systems.  In the first 20,000 rows of depths 10/11, canonicalizing unmarked/marked residual parents with nauty gave very little compression:

- d10: 16,113 usable rows -> 14,506 unmarked parents, 16,066 marked parents
- d11: 15,571 usable rows -> 13,872 unmarked parents, 15,571 marked parents

So the enlarged-Hindman route is mathematically useful, but a parent-census certificate would not obviously be small.  The CSP success evidence suggests a uniform construction or a compact certificate-generation rule is still needed.

## 6. Fixed five-coloring/pair-edge solver evidence

Separately, for five-colorable large-block rows, a simple fixed large-block coloring plus pair-edge list coloring is experimentally very strong:

- full scan d6--d8: 299,808 five-colorable rows;
- first DSATUR five-coloring + pair-edge MRV succeeded on 299,782;
- all five stored failure examples succeeded immediately with the second proper large-block coloring.

Random exact-chromatic-coloring samples at depths 6--11 also had zero unresolved failures; one depth-11 first exact coloring failed but the second exact-five coloring succeeded.

This is additional evidence that the high-pair support13 lane is constructively easy once a suitable large-block five-coloring is chosen, but it is not yet a proof or kernel certificate scheme.

## 7. Recommended next steps

1. Sharpen `HighPairColorableSupport13Endpoint` with explicit large-graph five-colorability.
2. Split the endpoint into:
   - r1 enlarged-Hindman lane;
   - r2 exact-five boundary lane.
3. Kernelize the r1 residual split-certificate format:
   canonical residual large masks + vertex ordering permutation + deterministic completion-line order + 4-bit colors, with distinguished-line color constrained to zero.
4. Independently enumerate/classify the roughly 35k exact-five r2-only rows and test whether the fixed five-coloring/pair-edge certificate format covers all of them.
5. Investigate a uniform missing-color/recoloring proof for the r1 split CSP; without such a proof, enumeration completeness remains the bottleneck.
