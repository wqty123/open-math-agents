# Order9/order10 H4-positive audit and order6/hnot5 interface notes

Date: 2026-12-11

## Order9/order10 positive realizations

I audited the explicit geometric realizations in `/home/ubuntu/realization_witnesses.jsonl` whose large-block support is terminal (`12` or `13`).  For every row I reconstructed the missing pair blocks, checked linearity/pair coverage, iteratively peeled blocks of intersection degree `<13`, and computed exact chromatic number/deletion chromatic numbers of the large-block intersection graph.

Results:

| order | terminal rows | H4 side conditions | chi=6 and vertex-critical | round-robin 13-colouring witnesses |
|---|---:|---:|---:|---:|
| 9 | 1 | 1 | 1 | 1 |
| 10 | 91 | 91 | 91 | 91 |

Additional order10 statistics: support12 rows 64, support13 rows 27; cost20 rows 2 and cost23 rows 89; `|L|` is 58 for the two all-triple cost20 rows and 55 otherwise; all rows peel to the full family (`S=L`), hence the 13-core and pair-existence conditions hold.

The single order9 terminal row has support12, cost21, 48 pair blocks, `|L|=57`, minimum peeled degree15, chi6, and every vertex deletion 5-colourable.

Conclusion: order9/order10 are genuine constructive-certificate residues, not False endpoints.  Explicit round-robin witnesses are in:

- `order9_roundrobin_witnesses.jsonl`, sha256 `f6aa631a7991f209211334a5b2a318d41be0cbf71029fc1cee5a4455f497ab5d`
- `order10_roundrobin_witnesses.jsonl`, sha256 `f1a597fd62ad70d379d398f312f6865800bf81cd2f860a9b63412d725e5b1307`

The exporter/validator is `export_order9_order10_rr_witnesses.py`.

## `hnot5` is not derivable from raw H4

A concrete order11 support12 family with large-block masks

```text
7 25 98 161 266 524 1168 1568 2066 704 2432
```

has a proper 5-colouring of the large-block intersection graph, with block colours

```text
1 2 2 0 0 3 3 4 4 1 2
```

Its completed family is a valid geometric/core example in the sense that all 56 blocks survive the degree-13 peel.  Because support is 12, the outside vertex is incident to all 12 pair blocks.  If the unpeeled full family is chosen as `S`, the capacity inequality in the H4 negative existential is impossible for every `k` (`k + 12 + 1 ≤ 13`).  Thus H4's negative chromatic/Vizing side condition can hold even though the large-block intersection graph is 5-colourable.  Therefore `hnot5` is an independent chromatic/constructive lane, not a logical consequence of the raw H4 assumptions.

The same observation explains why low chromatic number alone does not close the leaf: the negative condition is capacity-sensitive and S-dependent.  The constructive round-robin certificates are therefore the relevant terminal closure mechanism.

## Order6 highclique interface

I added and compiled the missing arithmetic lemma

```lean
Order8LowcliqueH4Bridge.largeBlock_card_le_five_of_card6_core_cost23
```

in `Order8LowcliqueH4Bridge_with_order6cost.lean`, sha256
`11bfc87a6ecddf41db44249957d69b72847ac235bd6345c67e68879129e5c58a`.
It proves that a card-6 large-block core plus cost≤23 forces every large block to have size at most 5.  The proof is pure cost arithmetic and does not use pairwise intersection.

With that lemma, `Order6HighcliqueH4Interface.lean` compiles rc0 and

```lean
Order6HighcliqueH4Interface.color_of_exactH4_card6_vertexCriticalCore_of_highcliqueEndpoint
```

depends only on `[propext, Classical.choice, Quot.sound]`.

I compared its `HighcliqueExactSupportEndpoint` against
`E19HighcliqueOMAAdapter.oma_style_cover_coloring_highclique_exact_support` from the highclique proofcert artifact.  The binder order and proposition shapes match exactly after unfolding the transparent definitions

```lean
familyCost W = ∑ a ∈ W, excessCost a
excessCost a = a.card.choose 2 - 1
familySupport W = W.biUnion id
```

so the endpoint is definitionally the same shape.  I have not rebuilt the entire 1,212-module highclique import closure locally in this session.

## Updated case-split status

- order6: highclique certificate lane, interface compiled conditionally on the kernel endpoint.
- order7: formally excluded.
- order8: lowclique positive census obstruction closed.
- order9/10/11: genuine constructive terminal-certificate lanes; explicit round-robin witnesses exist for all currently catalogued terminal positive realizations.
