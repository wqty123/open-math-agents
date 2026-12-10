# R2.H2 matching/Vizing framework notes

Date: 2026-12-09. Scope: whether Cameron-Lyons PR #237529 (k=4) and #239090 (k=5) can help dense `R2.H2` / k>=6. This is an analysis note only; no competitor proof is copied here.

## Reusable general components

The genuinely reusable part is not the K4/K5 finite dispatch but the general matching-family interface:

- `color_of_matchFamily` is fully general in `n,m`. If large blocks are already properly colored into `m` colors, `S c` is the union of blocks of color `c`, and `F` is a `MatchFamily` covering vertices enough that `m <= sum_{B ni v}(|B|-1) + cov F v`, then Vizing colors the remaining pair edges with `n-m` extra colors.
- `circleOddMatch`/`circleEvenMatch` and `circleZFamily` are general outside-vertex factorizations. For a set `Z` disjoint from all large blocks and all `S c`, they cover every vertex of `Z` in every color when `|Z|` is odd and `m <= |Z|`, or even and `m+1 <= |Z|`. In the odd case they need one free inside witness `w c` outside `Z ∪ S c` for each color.
- `unionMF` and `mfOfPairs` are generic constructions for combining explicit matching families.

Important comparison: our accepted R1-derived artifacts already contain related matching/Vizing machinery (`F.N`, complement pair graph, residual Vizing edge coloring), but much of it is specialized to `Fin 13` or embedded inside large reductions. The Cameron-Lyons interface is cleaner and fully general in `n,m`; copying the exact fixed-k proofs is not needed to reuse the abstraction.

## Why fixed K4/K5 dispatch does not directly generalize

The final k=5 theorem assumes exactly five large blocks and classifies their intersection graph:

1. two vertex-disjoint nonedges;
2. three pairwise disjoint blocks;
3. one disjoint pair/star (`chi <= 4`); or
4. complete K5, then finite maximum-incidence tables.

This is not a black-box route for k>=6:

- the intersection graph classification grows with k;
- the finite tables are tied to four/five blocks;
- dense `R2.H2` has `n < k`, so even an injective large-block coloring already uses too many colors;
- merging disjoint blocks can reduce the number of colors, but finding enough disjointness is precisely the hard structural part.

## Best target interface

The best immediate target is the sparse/count-bounded residual, not the dense `n<k` residual:

`Erdos19.erdos_19.R2.H2.R1.H1.R1.H3.R1.H2.R1.H1`

and its transported twin under `R2.H2.R1.H2...`.

This leaf has large-block count `m <= n`, a critical core, pair-degree/high-slack obstructions, and Theorem-C-style exclusions. Because `m <= n`, one can color large blocks injectively with `m` colors. The remaining problem is exactly to construct a `MatchFamily` satisfying the coverage inequality. Thus `color_of_matchFamily` is a natural compression interface here.

`circleZFamily` should remove vertices outside the union of large blocks when the outside set is large. The difficult residual is vertices inside large blocks, especially vertices lying in only one large block; criticality and the pair-degree assumptions must supply enough internal matching edges. This remains the mathematical core and is not solved by the competitor dispatch.

For dense `n < k`, the same interface cannot start with injective coloring. It first needs a separate theorem coloring/merging the large-block intersection graph into fewer than `n` color classes. The disjoint-pair/disjoint-triple frontier under the large-core branch is therefore more relevant than K4/K5 fixed-count machinery.

## Additional finite-high-support observation

The n=13 high-support leaves are closer to the matching framework than their path names suggest. In the `H4.R1` reduction:

- H1 assumes `chi'(L3)=4` and `6 <= |L3| <= 11`;
- H2 assumes `chi'(L3)=5` and `6 <= |L3| <= 11`;
- both have maximum block size at most 5 and support at least 12 of 13 vertices.

Thus the `m` in `color_of_matchFamily` can be the chromatic number 4 or 5, not the number of large blocks. Exact K4/K5 dispatch still does not apply because color classes may contain multiple mutually disjoint large blocks, but the general interface is highly relevant. Since the outside set has cardinality at most 1, `circleZFamily` is not the bottleneck; the bottleneck is an internal matching family across a union of disjoint blocks in each color class.

H3/H4 assume `chi'(L3)>=6` with support exactly 12 or 13. Those are less aligned with the k=4/k=5 machinery.

## Frontier categories in `r2h2_minimal.json`

The exact 26 open leaves split into three categories:

- 10 small-finite leaves under the sparse/dense `H1` finite branches: one n=12 `H2.R1.H4` leaf per side, plus four n=13 high-support leaves per side. Matching/Vizing is not the first tool here; finite certificates or the existing high-support analytic tables are more relevant.
- 8 remaining-critical direct-H3 leaves: four large-block residual leaves and four small-block residual leaves, duplicated across the sparse/dense R2 transport lines. The small-block `H2.R1.H1` leaf is the best matching-family target.
- 8 dense large-core structural leaves: disjoint-triple and disjoint-pair/matching frontier. These need large-block intersection-graph coloring/merging, not fixed-count K4/K5 dispatch.

## Consequences for artifact scanning

High-value scan targets:

1. any generalized `MatchFamily` construction or theorem proving the coverage inequality from critical-core/pair-degree assumptions;
2. any theorem coloring the intersection graph of large blocks with fewer than `n` colors in dense cases;
3. disjoint-pair/triple matching results that reduce chromatic number of large-block intersection graphs.

Low-value scan targets:

1. exact k=4/k=5 proofs whose main content is finite intersection-graph dispatch;
2. finite n=11/12/13 certificates, except for the small finite leaves already tracked in `r2h2_minimal.json`;
3. Vizing restatements without a matching-coverage construction.

## Batch packaging observations

`r2h2_status.json` now includes `size_bytes`, `batch_memory_risk`, `lean_seconds`, and `peak_rss_bytes` where measured.

Measured example: the two small-H2 `H3` proofs are only about 485 KiB but their Lean processes reached VmHWM about 9.0 GB sparse / 8.8 GB dense and each took about 13.6 minutes. They must not be put in a 6G-capped batch lane. Treat all files over about 400 KiB as high-risk single-file PRs unless a direct peak measurement says otherwise; 300-400 KiB files still need measurement.

Batch topology rule confirmed by the main-session audit: a `[batch]` may combine a proof with its direct reduction because proofs are checked after accepted reductions, but it cannot carry chained multi-level reductions because all reductions in a batch are checked against the same phase-start TIP.
## Validated backup split for non-uniform structural leaf

`reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R2.lean` is now locally official-checker accepted (32.6s, peak RSS 7.73GB, audit `OMA_AUDIT_7659d315a7398a8fac70589fd0c92ed9`). It is a dense port of stalled PR #228401 and gives an alternative three-way split of the same non-uniform deficiency-1 leaf already split by the larger `...H1.R1` artifact. Treat it as a backup/alternate frontier rather than part of the minimal tree until the main session decides which split is more promising.


## Kahn/bounded-rank applicability check

The upstream Kahn machinery is stronger than initially assumed: `proofs/Erdos19.erdos_19.variants.kahn.R1.H1.lean` and `...H2.lean` are already present in the merged upstream tree, and `proofs/Erdos19.erdos_19.variants.kahn.lean` closes the asymptotic `(1+eps)n` variant by combining them. The useful general statement is:

- for each fixed `q`, every linear hypergraph with edge sizes in `[2,2q]`, maximum degree at most `D`, and lists of size at least `D+D/q` is list-edge-colorable once `D` exceeds a constant depending on `q`;
- the reduction also contains reusable rank-stratification machinery: large edges greedily, medium edges via bounded-rank coloring, small edges via list coloring with blocked colors removed.

However this is not a direct black-box closure of dense structural H2 (`forall A, A.card < 2r`):

1. `r` is variable and can grow like `sqrt n`; choosing `q=r` makes the Kahn threshold depend on `r`.
2. In the formal proof the threshold is explicit but enormous: the `uniform_list_coloring` witness contains a term proportional to `(c_exp * gamma_C)^(-6)` with `gamma_C = exp(-24 r^3)`, so it is exponential in `r^3`. Since the leaf only gives roughly `n >= 2r^2-r`, large `r` is not controlled by that threshold.
3. Fixed `q` only handles edges of uniformly bounded size. Large-but-sublinear edges remain, and crude greedy bounds are too weak by about a factor of two: for edge size `s`, vertex degree in the large-edge subhypergraph is at most about `n/s`, while maximum edge size can still be about `2r`, giving line-graph degree up to roughly `2rn/s`; this exceeds `n` unless `s` is comparable to `r`, reintroducing variable-rank Kahn.

Thus Kahn is highly valuable as a compression/proof component, but it does not bypass the exact structural obstruction. A plausible use is inside a larger exact argument: fixed small-rank buckets or the small-edge part after large/medium edges have been handled, not as a standalone leaf closer.

The original EFL paper (`arXiv:2101.04698v3`) confirms the shape of the remaining difficulty. Its bounded-edge case uses reservoir + nearly perfect coverage + absorption + Vizing/overfull machinery, not Kahn alone. Sections 2.1 and 11 are the relevant mathematical map; the exact `n`-versus-`n+1` improvement is precisely the hard structural part mirrored by our leaves.

## H1.R2 backup-leaf mathematical shape

The three validated backup leaves from `...H1.R2` are strict group-packing improvement obligations. The baseline clusters `insert (L i) (R i)` give saving exactly `sum |R i|`; each leaf asks for one extra saving:

`(sum_i |R i|) < |biUnion G'| - |G'|`.

A merge/split is nontrivial because cross-cluster `Disjoint` in the hypotheses is only disjointness as finsets of blocks, not vertex-disjointness of the blocks themselves. The star hypotheses provide some vertex-disjoint large leaders (`Disjoint (L i0) (L j)`), but do not directly imply that entire clusters can be merged. This is the precise mathematical bottleneck; it is not merely a missing Lean glue proof.

## Faber-Harris medium-edge route

A potentially better structural decomposition target is the Faber-Harris theorem (`arXiv:1707.08372`): for fixed minimum edge size `i>=3` and `eps>0`, a linear hypergraph whose edge sizes are at most `C_{i,eps} sqrt n` has list chromatic index at most `(1+eps)n/(i-1)`. The paper is only five pages because it delegates to two deep ingredients:

1. Kahn's fixed-rank asymptotic list edge-coloring theorem (already formalized upstream in the `variants.kahn` subtree);
2. a locally-sparse graph list-coloring theorem: max degree `d` and at most `f` triangles per vertex implies `chi_list = O(d / log(d^2/f))` (not currently known to be formalized in the artifact tree).

This is directly relevant to the structural H2 leaf (`r <= |A| < 2r`). If `n` is sufficiently large compared with `r^2`, then `2r <= C sqrt n`, and the Faber-Harris bound is at most about `n/(r-1) <= n/2` for `r>=3`, far below the available `n` colors. Thus a profitable split is conceptually:

- medium-edge regime: `n` large relative to `r^2`, attack through Faber-Harris/local-sparsity list coloring;
- near-projective regime: `n = O(r^2)`, where the criticality degree inequalities are tight and the problem becomes the hard projective-plane-like structural core.

The second ingredient is the missing formal theorem. The first ingredient alone is insufficient because fixed-rank Kahn thresholds are exponential in the rank, while `r` can grow with `n`.

## Faber-Harris universal-constant refinement

A key refinement of the medium-edge route is to apply Faber-Harris with fixed `i=3`, not with `i=r`. Since the structural H2 leaf has `r >= 3`, minimum rank at least `r` also implies minimum rank at least `3`. With `epsilon=1`, the theorem gives list chromatic index at most `2n/(3-1)=n` whenever maximum edge size `<2r` is at most the universal constant times `sqrt n`. Consequently there is a single universal `M` such that `M*r^2 <= n` should close the medium-edge regime for every `r`. The near-projective residual is then genuinely `2r^2-r <= n < M*r^2`, a constant-factor projective-plane-like window rather than an `r`-dependent artifact of the reduction.

This exact interface is now formalized and kernel-clean in:

- `reductions/Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean` (audit `OMA_AUDIT_0082953eed5c63842fd1376c157bf581`);
- dense twin `reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean` (audit `OMA_AUDIT_ce6671128cc7e8b09b4f69f654ecdf14`).

Both split into: H1 the universal Faber-Harris medium-edge theorem; H2 the near-projective residual with all blocks close to minimum rank (`2|A| < 3r`); H3 the same residual with a significantly larger block (`3r <= 2|A|`).

## Brooks-critical structural split and externally ported Brooks proof

The external `mathdiscoveries/erdos-faber-lovasz-small-n` repository is not directly importable into OMA (Mathlib v4.35.0 versus v4.33.1), but its finite-graph Brooks theorem was mechanically useful. The graph part of `Brooks.lean` was ported with attribution; only a minor coercion adaptation was needed.

Validated artifacts:

- Brooks-critical reduction `reductions/Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R2.lean`, audit `OMA_AUDIT_4a348ddfa77b9b6d529748ab6eb43cf2`;
- dense twin `reductions/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.lean`, audit `OMA_AUDIT_0f284c8c0541690cf82bd843521dcb52`;
- direct proof of the Brooks branch `proofs/Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1.lean`, audit `OMA_AUDIT_a8b4357ae23e6ad45105d96507f447c5`, 13.1s, peak RSS 7.28GB;
- dense twin direct proof `proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H1.lean`, audit `OMA_AUDIT_646ef1253f0b090d12af718f9b9877d5`, 16.9s, peak RSS 7.31GB.

The Brooks split is structurally sharp:

1. H1, now proved, handles the bounded-degree/no-large-clique line-graph case by Brooks' theorem;
2. H2 retains the original critical hypergraph plus a strictly high-degree block (line-degree `> n`);
3. H3 retains the case of a pairwise-intersecting family of size `> n` while all line-degrees are at most `n`.

H3 is the projective-plane-like obstruction. It cannot be ruled out by elementary disjointness counting: projective planes show that cross-class intersections outside a fixed block can overlap heavily. The relevant theorem is a de Bruijn--Erdos-type bound for pairwise-intersecting linear hypergraphs; in the non-star case clique size is controlled by the number of vertices/edge-size parameters, but the regime `n ~= C r^2` remains genuinely hard.

The external repo's low-`n` min-rank theorem (`n <= r^2+r-2`) does **not** apply to this leaf because the leaf has the opposite inequality `2r^2-r <= n`. Its matching-matrix certificates are finite/configuration-specific and not a general asymptotic closure. Brooks is the immediately reusable general component.

## Canonical-augmentation enumeration note

R1 finite-certificate session reports canonical depth counts `1,2,5,16,54,250,1419,9768,71311,482568` for depths 1--10, with its canonical-augmentation accept rule agreeing with full canonical deduplication at low depth. Conclusion: naive exhaustive matrix certificates are too large unless combined with chromatic/structural pruning or replaced by an argument avoiding per-configuration certificates. Source archives are in this session's attachments; they are useful for finite leaves but not yet a general structural closure.

## Fisher/de Bruijn--Erdos eliminates the Brooks large-clique branch

A direct formal proof of the nonuniform Fisher inequality is now kernel-clean in both Brooks split lines:

- `proofs/Erdos19.erdos_19.R1.H2.R1.H1.R1.H1.R1.H2.R2.H3.lean`, audit `OMA_AUDIT_bdc4218117a29f41501cab487f5acc2a`, 11.4s, peak RSS 7.23GB;
- dense twin `proofs/Erdos19.erdos_19.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R2.H3.lean`, audit `OMA_AUDIT_d1f7b76e080e7160d1cbce071c45bff4`, 11.1s, peak RSS 7.25GB.

The proof is self-contained linear algebra. Incidence vectors of a pairwise-intersecting family in a linear hypergraph are linearly independent over `ℝ`: if a combination vanishes, dotting with each incidence vector and summing the resulting coefficient equations forces all coefficients to vanish. Since the ambient vector space has dimension `n`, any such clique has at most `n` edges. Therefore the `(n+1)`-clique hypothesis in Brooks `R2.H3` is impossible and the branch is vacuous.

This removes the projective-plane-like clique obstruction entirely. In the Brooks-critical decomposition the only remaining unproved branch is `R2.H2`: a critical hypergraph containing at least one strictly high-line-degree block (`degree > n`).

## MAF checker audit forwarded from finite-certificate lane

The independent audit of `check_maf.py` is broadly positive for *finding* MAF witnesses but not for proving their absence:

- the 13-core extraction direction is correct for choosing a critical core containing all large blocks;
- large-coloring, matching, disjointness, saturation, and saturated-residual-forest constraints align with `E19H4Core.color_of_match_absorb_fournier`;
- random brute-force checks found no mismatch in the cycle finder.

Caveats: the script is missing `filter_critical.py` in the distributed bundle; `N c` in the Lean theorem is not explicitly restricted to actual pair edges or even syntactically to `M`, so the CP-SAT search is a sound restriction but UNSAT/timeout is not a NoMAF proof; timeout and UNSAT are not distinguished; positive witnesses should be exported and checked by an independent simple checker rather than the same incremental cycle finder. Thus 450/450 positives are strong heuristic evidence that exact-5 high-support candidates usually admit MAF, but not yet a theorem or certificate set.

## MAF enumeration filter caveat

The canonical-enumeration lane found a serious `gen_biglines_par.cpp` filtering bug: terminal filtering used `cost<15`, but the counting sieve only proves the upper-bound direction `cost=2x3+5x4+9x5<=23`; it does not justify `15<=cost`. Consequently exact-chromatic candidates with cost 12--14 were systematically omitted, including the support-13 star-like example `[[0,1,2],[0,3,4],[0,5,6],[0,7,8],[0,9,10],[1,11,12]]` (m=6, cost12, exact chromatic 5); even this corrected low-cost example reportedly admits a k=5 MAF, so the omission must be fixed but does not yet invalidate the heuristic MAF-positive trend. The `L.card` arithmetic is `78+m-(3x3+6x4+10x5)`, so `55<=L.card` is indeed equivalent to `2x3+5x4+9x5<=23`. All MAF-positive sampling conclusions must therefore be rerun without the spurious lower cost bound before being treated even as heuristic evidence.

## External `ThreeUniform11to14.lean` audit

The external pure-kernel file does contain unified theorems `threeUniform_colorable_11_to_14` and `threeUniform_colorable_le_14` for a `LinearHypergraph` whose **every edge has cardinality exactly 3**. Local source inspection finds no `sorry`/`admit`/`native_decide` tokens outside comments, matching the main session's independent build report. Mathematically useful components include maximal pair-matchings, matching-complement critical-graph obstructions, Max-Cut halving, Brooks dispatch, and a self-contained STS(13) coloring argument.

Portability caveat: this is **not** a theorem about completed linear spaces or mixed-rank hypergraphs. It colors only the 3-uniform edges themselves. The n=13 high-support leaves in OMA have large blocks of sizes 3--5 plus the pair-completion edges; coloring only the triples with 13 colors does not automatically extend to the pair edges, because pair edges may meet many triple color classes. Thus the file cannot be black-box-applied to those leaves. The reusable part is the machinery: `critical_compl_matching_setup`/`no_critical_delta_le_k_small` are exact finite critical-core obstruction lemmas, and `MatchingCapacity.lean`'s matrix checker is the correct interface for certifying a completed-space coloring once a large-block coloring and pair-edge matrix are known. A viable finite route is therefore external obstruction machinery + MAF/strict-slack witness generation + matrix-style kernel certificates, not direct application of `threeUniform_colorable_11_to_14`.

## Strict-slack MAF structural lemma observation

For a completed linear space on 13 vertices, pair coverage gives the exact identity

`pairdeg(v) = 12 - sum_{B large, v in B} (|B|-1)`.

Thus positive demand for the strict target `pairdeg_residual(v) <= 7` has only four types:

| incident large excess | pairdeg | demand | available large colors |
| --- | ---: | ---: | ---: |
| none | 12 | 5 | 5 |
| one triple | 10 | 3 | 4 |
| one 4-block | 9 | 2 | 4 |
| two triples or one 5-block | 8 | 1 | 3 or 4 |

Every two positive-demand vertices have at least one common available color in the worst TT/TT case. Vertices lying in the same large block are nonadjacent in the pair graph, so the demand graph is dense complete-multipartite-like rather than complete. This suggests a finite list-edge-coloring lemma on demand vertices: choose a small number of pair edges with endpoint-compatible colors so every demand is met, after which `5 + residual <= 12` and the Fournier saturated-forest condition is vacuous. The strict 600/600 CP-SAT positives are heuristic evidence for this lemma, but still require independent witness export/checking and are not nonexistence proofs.

## Round-robin factorization MAF route

The proposed K13 round-robin construction is structurally compatible with `E19H4Core.color_of_match_absorb_fournier`, provided “pair edge” means an actual uncovered pair of the completed linear space and each selected edge's endpoints avoid the support of the corresponding large color class:

- K13 has a standard near-1-factorization into 13 rounds; each round is a matching, so any subset assigned to one large color satisfies `hNmatch`.
- Injecting distinct large colors into distinct rounds makes cross-color matching conflicts irrelevant.
- Avoiding the color support exactly proves the `hNL3` disjointness condition.
- The remaining obligations are only the residual-degree bound and the saturated-forest condition.

This is a much smaller existence problem than arbitrary CP-SAT MAF search: for fixed color-support/replication data there are only `13*12*11*10*9 = 154440` color-to-round injections. The reported high yield of valid injections is therefore credible as a structural phenomenon rather than a numerical accident. It also explains the inverse degree/availability tradeoff: vertices in no large block have maximum pair degree but all five colors available; vertices in larger/more numerous large blocks need fewer matching edges but have fewer available colors.

Independent-audit caveat: the exact factorization-search script was not included in the attachments available here, so edge filtering, round-robin indexing, and forest validation could not yet be line-checked. Before treating even positive results as witnesses, export one `(color -> round, selected edges)` witness per configuration and recheck actual-pair membership, support avoidance, residual degrees, and acyclicity independently. If the uniform existence theorem can be proved over replication patterns rather than configurations, this is currently the most promising finite n=13 route.

## Kang--Kelly--Kuehn--Methuku--Osthus large-edge machinery relevant to high-degree residual

The high-line-degree residual is in the large-edge regime of the published EFL proof. Section 5 of arXiv:2101.04698 has three elementary components that are more realistic formalization targets than the full nibble proof:

1. Observation 5.2: a matching of size `e(H)-n` in the complement of the line graph gives an `n`-edge-coloring by assigning each matched disjoint pair one color.
2. Proposition 5.3: if `2t` distinct pairwise-intersecting edges can be ordered into `t` “useful pairs” (`|N(e)∩N(f)| <= n-2`), then a greedy choice of outside partners produces such a complement matching.
3. Proposition 5.4: if a large unmatched clique in the line graph consists of useful pairs, the same closure applies.

These connect directly to the formalized Fisher bound: unmatched vertices of a maximal complement matching are pairwise intersecting in the hypergraph, hence form a clique bounded by the Fisher/de Bruijn--Erdos theorem. Fisher alone gives only about half the required matching size, so the useful-pair/common-neighborhood structure is the missing step.

Lemma 5.1 itself is not directly applicable without a constants audit. It requires every edge size at least `(1-delta)*sqrt n` with `delta` in a small hierarchy. Our structural leaf has `r <= |A| < 2r` and `n ~= 2r^2`, so the lower ratio is only about `1/sqrt 2` (`delta ~= 0.293`), likely far larger than the hierarchy permits. The exact propositions 5.2--5.4 are nevertheless constant-free and should be ported/ compared against the existing `E19TutteBerge`/group-packing machinery before attempting the asymptotic lemma.

## Terminology warning: two different matchings

Do not conflate a hypergraph matching (a set of pairwise vertex-disjoint hyperedges) with a matching in the complement of the line graph. In the latter, each matched pair consists of two disjoint hyperedges and no hyperedge is reused, but hyperedges from different pairs may intersect. Observation 5.2 and the useful-pair arguments use the latter. Consequently vertex-capacity bounds such as `matching_size <= n/r` do **not** bound complement-line-graph matchings, and Fisher's bound does not trivially make dense high-minrank leaves vacuous.

## Exact useful-pair threshold for the structural leaf

The useful-pair machinery may fit the structural leaf better than the asymptotic `(1±delta)sqrt n` wording suggests. For two intersecting edges `e,f` meeting at `w`, the standard estimate is

`|N(e)∩N(f)| <= (|e|-1)(|f|-1) + d(w) - 2`.

In the structural leaf `d(w) <= (n-1)/(r-1) = O(r)`. If `|e|,|f| <= 4r/3`, then for most `r` the first term is at most about `16r^2/9`, strictly below `n ~= 2r^2` with a linear-order margin; exact arithmetic gives positivity of `2r^2/9 - r/3 - 1`, hence the pair is useful for sufficiently large `r` (and `r=3` needs separate finite handling). Thus intersecting pairs of smallish edges are automatically useful.

Moreover, large edges above such a threshold must be rare in the dense critical regime: pair-volume counting gives `sum_E |E|(|E|-1) <= n(n-1)`, while the baseline `r(r-1)K` already consumes almost all available volume when `K >= 2n+1` and `n ~= 2r^2`. Each edge above `(4/3)r` consumes an additional positive fraction of `r^2`, so asymptotically only `O(r)` such edges can occur versus `Theta(r^2)` total edges. This is precisely the counting reason the useful-pair/complement-matching route is plausible. The remaining hard formal work is to turn this volume rarity into a sufficiently large useful-pair family inside the unmatched line-graph clique, rather than to establish usefulness pair-by-pair.

## R1 finite enumeration update relayed for main-session pickup

R1 reports a potentially decisive finite H3/H4 route: after removing the erroneous lower cost filter and enumerating all color states, not-5-colorable canonical candidates at depths 6/7/8/9 are only 2/61/606/1210. Independent witness extraction and a pure-Python validator reportedly confirm MAF witnesses for all 669 depth6--8 candidates, satisfying the Lean large-coloring, matching, compatibility, residual-degree, and acyclic-saturated conditions. Most witnesses use k=6, some k=7; raw JSON about 144KB. If validated independently, the bottleneck shifts from per-config matrix coloring to certifying canonical-enumeration completeness inside Lean. Terminal output now correctly uses `!colorableK(...,5)`, not exact chromatic 6.

## Canonical enumeration corrections and finite-route scale estimate

R1's detailed audit found that the distributed `gen_biglines_par.cpp` still had the invalid terminal exclusion `cost < 15`. The only valid upper filter is `cost = 2x3+5x4+9x5 <= 23`. Corrected low-cost examples exist at support13/cost12/exact-chromatic-5; corrected depth counts are at least m6=195 and m7=3908 rather than 193/3885. Other audited pieces are favorable: nauty's bipartite incidence encoding is mathematically appropriate, canonical-depth representative expansion is complete, pairbit linearity checks are correct, bitset size is sufficient, and chromatic prefix pruning is sound for exact4/5 targets.

Scale estimates make exact5 per-class certificates unrealistic: even ideal compressed witnesses imply tens of megabytes plus canonical-tree overhead and enormous kernel validation cost. The preferred mathematical route is therefore to formalize or refute the empirically universal round-robin factorization-MAF theorem. Finite enumeration remains plausible mainly for the chi>=6 branch, where candidate counts are three orders of magnitude lower and depth6--8 witnesses have already been independently validated.

## Factorization-MAF evidence boundary

R1 reports that the fixed K13 near-factorization plus color-to-round injection also succeeds for all tested chi>=6 candidates: depth6--8 669/669 and depth9 1210/1210. Boundary tests on 200 random cost<=23 configurations show many failures when support is low or m<6, but 14/14 successes after imposing support>=12 and m>=6. This is important evidence that the phenomenon is tied to the actual high-support/large-block hypotheses rather than being a random artifact. The proposed unified theorem is therefore: for m6--11, weight<=23, support>=12 configurations in the relevant exact4/5 or chi>=6 classes, some color-to-round injection yields strict factorization-MAF. If formalized, direct witness chains for the millions of exact5 candidates become unnecessary.

## Useful-pair compression formalized

A new reduction of the sole Brooks high-degree residual splits it into (i) the finite useful-pair compression theorem and (ii) the residual in which no sufficiently large useful-pair configuration exists. The sparse reduction is official-checker accepted (`OMA_AUDIT_4046450233fe58d2f407ac2a603742f7`). The first branch has already been proved by adapting the Apache-2.0 `plby/lean-proofs` implementation of the KKKMO useful-pair argument; it is official-checker accepted with clean axioms (`OMA_AUDIT_fcbf4e20e5e35c6ad3f9e0951bb3adcc`). Thus the entire Brooks line is now reduced to a single extremal scarcity leaf: a high-line-degree critical hypergraph with no large family of pairwise-intersecting useful pairs.

The proof uses two independent ingredients: compression of disjoint pairs into shared color labels, and the greedy selection of outside partners guaranteed by the common-neighborhood bound defining useful pairs. It is constant-free and does not depend on asymptotic local-sparsity machinery, so it is directly reusable in both the R1 exact and dense twin lines once the dense parent chain is in place.

## Chi>=6 ancestor-closure size

R1's canonical parent-link trace gives a much smaller relevant subtree than the full enumeration: 50,771 total relevant nodes through depth11, with depthwise relevant/total counts 2/3, 5/12, 15/60, 59/285, 172/1606, 567/8666, 1930/52828, 5211/263034, 10206/552113, 20657/3647787, 11947/2729981. This makes the H3/H4 finite route potentially competitive with the k4-sized certificate scale. The caveat is essential: reverse closure only measures positive branches; a Lean completeness certificate still needs dead-frontier/bounded-lookahead justification proving that omitted 5-colorable children cannot acquire a chi>=6 descendant. The next useful statistic is the number of distinct canonical children/dead frontier nodes reachable from the relevant closure.

## Important caveat on the useful/direct pair-compression split

The useful-pair and direct pair-compression artifacts are formally correct but should **not** be treated as a mainline simplification of the Brooks high-degree critical leaf. In that leaf `K.card >= 2n+1`. Direct pair compression cannot suffice even in principle: coloring `m` edges with `n` colors solely by pairing requires at least `m-n` disjoint pairs, hence at least `2(m-n)` distinct endpoints, impossible when `m > 2n`. Thus the negative/compression-deficient branch is automatic and is essentially the original problem. Similarly, a useful-pair configuration with `2(K.card-n)` pairwise-intersecting endpoints is ruled out in the high-density regime by the Fisher bound. These files are useful general finite compression machinery, but the real dense critical core must use groups of three or more disjoint edges; this confirms that the pre-existing group-packing reductions are the relevant frontier.

Audit references for the machinery, if needed elsewhere: sparse useful reduction `OMA_AUDIT_4046450233fe58d2f407ac2a603742f7`, sparse useful-pair proof `OMA_AUDIT_fcbf4e20e5e35c6ad3f9e0951bb3adcc`, correct dense useful reduction `OMA_AUDIT_23e5ab66d796ccd8c64b2f252059dabd`, dense useful-pair proof `OMA_AUDIT_efcbeece0d0558b0b194b9fd18adc611`, sparse direct compression reduction `OMA_AUDIT_4a16d8447806200ed2362df254e6dbf6`, sparse compression proof `OMA_AUDIT_7c059c2e68fb531eef1e59e39e7038db`.

## plby asymptotic proof independently build-verified

The full `plby/lean-proofs` checkout builds successfully (`8962` jobs, rc 0). Its final `#print axioms` output confirms `asymptotic_efl`, `asymptotic_efl_set_hypergraphs`, and `erdos19` depend only on `propext`, `Classical.choice`, and `Quot.sound`. Thus the repository is a genuine kernel-verified asymptotic EFL formalization, not merely source text. It still does not solve the exact all-small-n problem: the threshold is existential/nonconstructive and the proof combines few-missing-pairs and many-missing-pairs eventual branches.

The high-level dense branch is `eventually_color_pairComplete_of_few_missing_pairs`: it colors the pair completion using small classes/support, degree outliers, cross-matchings, and dense induced matching packing. This explains why the exact critical leaves are difficult: the asymptotic proof does not rely on a simple Brooks critical-core argument, but on a large pipeline whose quantitative slack disappears for small `n`. Reusable finite components may still include matching packing/outlier lemmas, pair completion, compression, and projective-core interfaces.

The relevant exact theorem signatures are:
- `eventually_color_pairComplete_of_few_missing_pairs`
- `eventually_color_of_few_missing_pairs`
- `eventually_edgeColorable_of_many_missing_pairs`
- `eventually_edgeColorable_of_large_minimum_size`
- `eventually_large_medium_dichotomy`

## Fundamental completeness barrier for the chi>=6 finite route

The small reverse ancestor closure (50,771 nodes) is encouraging but is not by itself a completeness certificate. The monotonicity direction is unfavorable: adding edges can turn a 5-colorable prefix into a chi>=6 extension, so one cannot prune a prefix merely because it is currently 5-colorable if the goal is to find all chi>=6 terminals. For every canonical node outside the positive ancestor closure, a certificate must prove the universal statement that **no** admissible depth<=11 extension becomes non-5-colorable. This is much stronger than exhibiting the positive branches and may dominate the certificate size/runtime. Therefore the reverse-closure count should be treated as a lower/positive-core estimate, not evidence that the full dead frontier is small. Quantifying distinct canonical children/dead frontier remains essential before investing in a kernel certificate.

## Dead-frontier compression proposal

R1 quantified the one-step canonical frontier from the positive ancestor closure. Positive hits exactly match the next relevant counts, but dead children are large: depth2..10 dead counts 28, 148, 1023, 5213, 22543, 115845, 236606, 513059, 258060. At depth11 the dead nodes have support distribution 10:6, 11:1425, 12:46959, 13:209670; hence 256,629 support>=12 dead nodes are necessarily 5-colorable.

A promising certificate compression is therefore not to store canonical dead rows. Instead store one or a few explicit 5-colorings for each depth10 positive ancestor and use them programmatically to refute final-block additions: most additions should be killed by a 3-bit color assignment for the new block when it remains pairwise compatible; rare additions requiring recoloring can use explicit exception witnesses. There are only 5,804 5-colorable depth10 positive ancestors (20,657 minus 14,853 chi>=6 terminals), so even 30 bits per ancestor is only about 22KB. The key missing statistic is coverage: how many dead final-block additions are certified by fixed parent colorings without recoloring, and how large the exception set is.

## K-even factorization prototype is OMA-compatible

I extracted the `EvenFactorization` section from the external `SingleBlockHnk.lean` into `prototypes/factorproto.lean` and compiled it under the OMA Lean v4.33.1/mathlib environment with no edits. It returns rc 0, and `#print axioms exists_perfect_matching_factorization` reports only `propext`, `Classical.choice`, `Quot.sound`. Thus the round-robin/near-factorization ingredient needed for factorization-MAF can be reused directly in future OMA proof bodies. For `K13`, instantiate the theorem on a 14th vertex/dummy set and delete the dummy point externally to the theorem statement.

## Pair-first strong coloring heuristic: structural assessment

The heuristic colors the uncovered pair edges first with 13 colors, while forward-checking that every large block retains a nonempty common unused color at all its vertices and that the large-block intersection graph remains list-colorable. This is mathematically a hypergraph-aware list-completion problem, not an ordinary degeneracy problem of the pair-edge line graph.

Why a simple ordering/list-degeneracy theorem is unlikely:
- The pair-edge graph itself is easy to 13-edge-color because it embeds in K13 and K13 has a round-robin 13-edge-coloring. The difficulty is entirely in creating common absent colors for large blocks.
- Those constraints involve intersections of absent-color sets over all vertices of a block, plus list coloring of the large-block intersection graph. A vertex ordering of pair edges does not capture this higher-order constraint.
- DSATUR success is evidence of large slack in high-support n=13 instances, not yet a proof. If a simple ordering theorem existed, it would amount to a new short proof of the difficult support<=13 case close to Hindman Theorem 8.3.

A more plausible structural proof is a Kempe-chain/local-recoloring argument: start with any round-robin-induced 13-coloring of the pair-edge graph, then recolor pair edges to increase the number of large blocks whose common list is nonempty and whose block intersection graph is list-colorable. The key inverse relation remains helpful: vertices with high pair degree have little large-block excess, while vertices in large blocks have more initial unused colors. This is the same demand-versus-slack structure exploited by strict MAF, so a proof may ultimately be equivalent to a slot-graph/b-matching theorem rather than a degeneracy theorem.

Support12 and support13 should be treated separately. In support12 there is a pure-pair vertex outside the large-block union; its 12 incident pair edges use 12 distinct colors, making the boundary coloring rigid but potentially enabling reduction/transfer arguments. In support13 every vertex may carry large-block incidence, so there is more flexibility but no forced star boundary.

Even if unproved, the heuristic is valuable as a witness-discovery mechanism. It can directly produce a full completion coloring; terminal validation is then just a properness check. It can also be converted toward MAF data by taking the colors used on large blocks and assigning all pair edges of those colors to the corresponding `N c`. Residual degree then drops by the number of large colors, although the Fournier forest side condition is not automatic. Thus it is a useful search/witness compressor, but not yet a replacement for the MAF theorem or canonical enumeration completeness.

## Strict factorization-MAF as a finite demand-covering problem

The strict `k=5`, residual<=7 objective can be reduced to a very small demand-covering problem. In a complete n=13 linear space, write `x(v)=sum_{B large containing v}(|B|-1)`. Then pair degree is `p(v)=12-x(v)`, and strict residual<=7 requires covering at least `need(v)=max(0,5-x(v))` pair edges incident to `v` by the five large-color matchings. Because only blocks of size <=5 occur in the hard finite range, positive-demand vertices have just a few types:

- `x=0` (no large block): need 5, and all 5 colors are vertex-compatible;
- one triple (`x=2`): need 3, with 4 compatible colors;
- one 4-block (`x=3`): need 2, with 4 compatible colors;
- one 5-block or two triples (`x=4`): need 1, with 4 or 3 compatible colors.

Thus only vertices outside all large blocks must be covered in every color; all other demand types have slack. In the round-robin factorization model, injectivity of color-to-round assignment makes cross-color disjointness automatic. For color c whose large-block union is `U_c`, a round edge is usable exactly when both endpoints lie outside `U_c`; a vertex can be covered by c only if it is outside `U_c`. The inverse demand/availability relation is exact: vertices inside more/larger blocks have lower pair degree and hence lower demand, but fewer compatible colors. This is a finite degree-constrained subgraph / f-factor problem in a union of five near-perfect matchings, and may be amenable to a Hall/max-flow-min-cut proof or a much smaller enumeration over color-support/replication patterns rather than configurations.

### Support12 normalization observation

For pair-first coloring, support12 admits a useful normalization. If `x` is the pure-pair vertex outside the large-block union, the 12 star edges `xv` must receive distinct colors. After permuting colors/vertices, they can be viewed as the star of a K13 round-robin coloring, with exactly one missing color at `x`. Deleting `x` then gives a highly structured template coloring of the pair graph on the 12 support vertices, but each vertex carries one vertex-dependent forbidden color. Thus support12 is not just a smaller instance: it is a rigidly normalized list-completion problem. This may make finite certificates or a transfer theorem easier than in support13, even though the large blocks themselves live one dimension lower.

## Focused audit: criticality/matching-complement versus mixed finite leaves

The external build of `ErdosFaberLovasz.ThreeUniform11to14` completed successfully (3170 jobs, rc 0). `#print axioms` reports clean axioms for `threeUniform_colorable_13`, `threeUniform_colorable_11_to_14`, `critical_compl_matching_setup`, and `no_critical_delta_le_k_small`.

Important generality: despite living in the 3-uniform file, neither `critical_compl_matching_setup` nor `no_critical_delta_le_k_small` has a 3-uniformity hypothesis. Their statements use only a linear hypergraph whose edges have size at least two. Thus the framework is already mixed-rank in principle. `critical_compl_matching_setup` says that a `(k-1)`-uncolorable edge-critical family with maximum line-degree <= k and clique number < k has `m=k+r` edges, complement/disjointness degrees in `{r-1,r}`, and maximum pair-matching at most `r`. This is directly reusable mathematical content.

But it does not directly solve the OMA mixed completion leaves:

1. For the full n=13 completion critical core, the relevant critical parameter is approximately `k=14` (uncolorable with 13, deletions 13-colorable). With `55<=|L|`, `r=|L|-k` is large, not the small endgame cases `(k=12,r<=6)` or `(k=7,r<=5)`. More fundamentally, pair compression cannot suffice when `m>2(k-1)`; triples and larger disjoint groups are necessary. Thus the full mixed dense leaf needs group packing, not just pair-matching complement.
2. The small endgame is potentially relevant instead to the **large-block intersection graph**, where `m` is only 6–11. For exact5/non5-critical families the parameter is `k=6`; for exact6/non6-critical families `k=7`. The external theorem covers only `k=7,S.card<=12` and `k=12,S.card<=18`, so it may help analyze non6-critical (chi>=7) large-block cores but not the main exact5/exact6 cases.
3. The missing `k=6` case is not an accidental omission. R1's unique low-degree/no-clique6 chi>=6 example (`m=11`, all triples) is exactly the kind of object that would obstruct a naive extension of the small-critical theorem to `k=6`: a non5-critical subfamily would have at most 11 vertices, degree <=6, and clique number <6. Therefore the correct goal is not “prove no k=6 critical family” but “use the same augmentation machinery to classify the exceptional k=6 endgames.” That unique example may be the small-rank analogue of the exceptional STS endgame in the 3-uniform proof.
4. Edge-size mixing itself is not the blocker; the blocker is the critical color parameter and the fact that dense completion cores require groups larger than pairs. The framework is therefore promising for analyzing large-block chromatic-critical structure, but not a direct replacement for MAF/pair-completion or group-packing.

Recommended use: port/adapt `critical_compl_matching_setup` as a general finite lemma, then develop a `k=6` exceptional-endgame classification rather than attempting to instantiate `no_critical_delta_le_k_small` directly. For full completion leaves, generalize the same complement counting from pair-matchings to disjoint groups of size 3+.

## Reusability of the merged analytic H3 proof for high-support exact4/exact5 leaves

The newly merged 364KB analytic proof is not directly applicable to the `6<=m<=11`, max-block<=5 leaves: its main theorem assumes `4<=m<=5`, and its volume arithmetic often uses `m<=5` or `sum |B|<=19`. In particular `color_of_large_block`, `color_of_three_coloring`, `color_of_four_coloring_k4`, and the seven canonical matching-table exceptions are narrow branch artifacts, not immediate general theorems for `m=6..11`.

The highly reusable parts are the universal engines:

1. `E19Fournier`: general simple-graph edge coloring with degree/forest control.
2. `color_of_hit_schedule`: fully general in `k` and the large-block family. Given a proper large-block `k`-coloring, supports `S_i`, and target sets `T_i` disjoint from `S_i` with `(T i).card+(S i).card<=13-k`, it constructively finds color-compatible matchings whenever `deg_L2(v)-hits(v)<=13-k` and at most two vertices are saturated. This is essentially a generalized, non-round-robin strict-MAF engine.
3. `exists_offdiag_transport`: fully general zero-diagonal transportation lemma. It is exactly the right tool for allocating hit demand among colors while respecting the rule that a vertex in support `S_i` cannot be hit by color `i`.
4. The canonical matching tables are not broadly reusable; they close seven rigid `m<=5` exceptions and would not scale to the large `m=6..11` configuration space.

Key quantitative caveat: summing the hit-schedule capacities gives total hit capacity at most `k(13-k)-sum_i |S_i|`. Because same-color large blocks are pairwise disjoint, `sum_i |S_i| = sum_B |B| = W`. For `k=5` this is `40-W`. In high-`m` all-triple cases `W` can approach 33, leaving only about 7 target-hit incidences, while empirical strict-MAF witnesses often need 8–18 endpoint incidences. Thus the existing hit-schedule capacity is too restrictive to cover the hardest high-`m` exact5 regimes universally. It is much more promising for exact4 (`k=4`, capacity `52-W`) and lower-volume exact5 cases.

The right generalization is therefore not to transplant the branch proofs wholesale, but to prove a new hit-existence theorem for `k=4/5`, `m=6..11`, max block<=5, high support, and bounded weight. Such a theorem can depend only on coarse color-support sizes and vertex replication types, so it may admit a much smaller finite pattern enumeration than full canonical configurations. Support12 should again be easier than support13 because the pure-pair cone vertex can be placed in several target sets; support13 has no such universal high-availability vertex.

Immediate recommendation: reuse/copy `color_of_hit_schedule` and `exists_offdiag_transport` as the core machinery, but treat `color_of_three_coloring`/`color_of_four_coloring_k4` as templates rather than direct solutions. Prioritize deriving coarse necessary/sufficient transport inequalities for exact4 first, then test whether any high-volume exact5 cases are outside hit-schedule capacity and require genuine Fournier/forest or factorization-MAF reasoning.

### Exact demand identity for generalized hit schedules

For a fixed large-block `k`-coloring, the hit-schedule degree requirement can be written entirely in terms of `x(v)=sum_{B containing v}(|B|-1)`. Since `deg_L2(v)=12-x(v)` and the residual budget is `13-k`, the required number of hits is `need_k(v)=max(0, k-1-x(v))` for the hard finite cases with n=13. In particular:

- exact4 (`k=4`): need `(3,1,0,0)` for `x=(0,2,3,>=4)`;
- exact5 (`k=5`): need `(4,2,1,0)`;
- exact6 (`k=6`): need `(5,3,2,1,0)` for `x=(0,2,3,4,>=5)`.

Because `x=1` is impossible, for exact5 there is an exact identity `sum_v need_5(v)=52-sum_v min(x(v),4)`. Thus high-overlap configurations are easier, not harder: if every vertex has `x(v)>=4`, no hits are needed at all for the degree bound. The difficult cases are configurations with several low-excess vertices (`x=0,2,3`). This converts strict/MAF existence into a finite excess-distribution plus transport problem. Crude global capacity is not sufficient by itself, but the m=6..11/high-support constraints force substantial overlap; a small enumeration of excess multisets and color-support intersections may be realistic.

## Exact5 hit transport: corrected counting and a plausible coloring-existence route

A counting correction is important: if `x(v)=sum_{B containing v}(|B|-1)`, then `sum_v x(v)=sum_B |B|(|B|-1)`, not `sum_B(|B|-1)`. Thus high-overlap configurations can have very low total hit demand even when total block volume is large. The exact5 positive-demand vertices are still only `x=0,2,3`, so each lies in at most one large block and hence at most one color class. This is exactly the zero-diagonal forbidden-color structure needed by `exists_offdiag_transport`.

For a fixed proper 5-coloring with support sizes `s_i`, the per-color hit capacity is approximately `max(0,8-s_i)`. If all supports are below 8, total capacity is `40-sum_i s_i`, and because same-color blocks are disjoint, `sum_i s_i=sum_B |B|` is coloring-independent. However imbalance can still increase effective capacity once some support exceeds 8: sacrificing one very large support color truncates its capacity at zero while increasing capacity in the other colors. For example five balanced size-6 supports give capacity `5*2=10`; a distribution with one support above 8 can have larger positive total capacity. Thus recoloring toward imbalance is a meaningful optimization, not a contradiction of volume invariance.

This suggests a concrete theorem/proof program:

1. Choose a proper 5-coloring of the large-block intersection graph maximizing a weighted capacity objective such as `sum_i max(0,8-s_i)`, perhaps lexicographically.
2. Use the fact that every positive-demand vertex is forbidden in at most one color to formulate a small zero-diagonal integral transportation problem. Demand types are only `(x=0)->4`, `(x=2)->2`, `(x=3)->1`.
3. If the transport problem is solvable, `exists_offdiag_transport` plus `color_of_hit_schedule` finishes without terminal coloring enumeration.
4. If every proper 5-coloring leaves the transport problem unsolvable, the obstruction should be a rigid/balanced color-critical configuration. Because exact5 means not 4-colorable and `m` is only 6–11, these exceptions may be classifiable using the criticality/matching-complement machinery rather than full canonical enumeration.

The immediate mathematical target is therefore not “show every fixed coloring works” but “show some capacity-maximizing proper coloring works, or classify the rigid exceptions.” A max-flow/Hall theorem may be enough once total/effective capacity is positive because each demand vertex is forbidden in at most one color.

## Bitpacked factor-MAF kernel benchmark

R1's improved packed-Nat checker (`decide +kernel`, round inverse nibble pack, 13-bit supports, 169-bit adjacency, leaf-pruning forest test) achieves about 0.06–0.075s per terminal leaf at 100 leaves per batch, with 1.66GB peak. Extrapolated serial cost for all 28,679 chi>=6 terminals is 30–36 minutes; chunked parallel validation could be minutes-scale. This removes the immediate kernel-runtime impossibility for H3/H4, though chunking/build design remains significant.

Soundness caveat: the benchmark uses full pair completion for residual degree/forest, not peeled critical core `M`. Only 3 of the 28,679 candidates reportedly have pair edges outside the core; those must be handled separately or the checker must model `M` explicitly.

## Unique low-degree chi6 example is an extremal hit-transport exception

The unique low-degree/no-clique6 chi>=6 example is instructive. Its vertex excesses `x(v)` are high: most vertices have `x=6` or more, four vertices have `x=4`, and the outside pure-pair vertex has `x=0`. For `k=6` the hit demands are therefore only `1` at the four `x=4` vertices and `5` at the pure-pair vertex, total demand `9`. In the computed 6-coloring, five color supports have size 6 and one has size 3, so the hit capacities are `(1,1,1,1,1,4)`, also total `9`. Thus the transportation problem is exactly tight.

The transport problem is solvable (there are four symmetric solutions), but every solution gives each positive-demand vertex exactly the minimum number of hits. Consequently all five such vertices have residual degree exactly `13-6=7`, so the saturated-vertex count is 5, violating `color_of_hit_schedule`'s requirement of at most 2 saturated vertices. This is a concrete rigid exception: total capacity equality forces saturation even when transport exists.

This example should be treated as the prototype boundary case for any hit-schedule generalization. A successful theorem likely needs either (a) a strict capacity/demand slack inequality excluding equality, with equality cases classified separately, or (b) a strengthened hit-schedule theorem replacing the at-most-2-saturated condition by a forest/acyclic condition closer to Fournier.

### Simple slack criterion

Let `D` be total minimum hit demand and `Z` the number of positive-demand vertices. Even when a transport solution exists, every vertex receiving exactly its minimum demand remains saturated. Thus a practical sufficient condition for the `<=2` saturated requirement is total excess capacity `E=C-D` large enough to give extra hits to all but at most two positive-demand vertices, roughly `Z-2 <= E` (plus compatibility constraints). The unique chi6 example has `E=0` and `Z=5`, so it is maximally rigid. This gives a clean split for a future theorem: prove transport with positive slack in generic cases, and classify the finite equality/near-equality cases separately.

### MILP hit-transport prototype

`prototypes/hit_transport_milp.py` is an exact scipy-MILP analyzer for a proposed large-block coloring. It computes vertex excesses, pair degrees, minimum hit demands, support capacities, then maximizes the number of positive-demand vertices receiving an extra hit. On the unique low-degree chi6 example with the computed 6-coloring, it confirms total demand=9, positive-demand vertices=5, transport feasible, but `max_unsat=0` and `saturated_count=5`, exactly the rigid obstruction described above.

## Corrected saturation semantics and stratified exact5 hit statistics

A key semantic correction: the saturated count in `color_of_hit_schedule` includes every vertex whose final pair degree equals `13-k`, including vertices with initial pair degree exactly `13-k` and zero minimum hit demand. Such boundary vertices can avoid saturation only by receiving an otherwise unnecessary hit. Both `prototypes/hit_transport_milp.py` and the new exact joint prototype `prototypes/joint_hit_milp.py` model this correctly.

The joint prototype is a pure scipy MILP for simultaneous large-block coloring and hit assignment. On R1's stratified canonical exact5 sample it reproduces the CP-SAT lower-bound rates closely in only seconds:

| m | valid | rate |
|---|---:|---:|
| 6 | 171/195 | 87.7% |
| 7 | 182/200 | 91.0% |
| 8 | 186/200 | 93.0% |
| 9 | 159/200 | 79.5% |

Failure is strongly associated with low overlap/low cost and many private vertices. Average cost is lower for failures in every layer; failures have more degree-1 private vertices and fewer degree-2 vertices. This supports the proposed inverse relation: high chromatic number forces intersection core density, but density consumes incidences and reduces private/low-overlap vertices, lowering hit demand. Low-cost star-like exact5 configurations are the rigid exceptions.

A simple naive slack inequality `(40-W)-D >= Z-2` separates all failures in the sample (every invalid violates it), but some valid configurations also violate it because the inequality ignores the ability to sacrifice colors with empty hit sets. Thus it is a useful rigidity statistic, not a necessary condition. Here `W` is total large-block volume, `D` total minimum demand, and `Z` the number of vertices with pair degree at least 8.

The exact5 failure families are small enough to classify layer-by-layer: in this sample, 24/18/14/41 failures for m=6/7/8/9 respectively. They should not be treated as evidence against the general hit route; rather they are the concrete exception classes for a strict-slack theorem plus finite rigid-case analysis.

### Transport is universal in the stratified sample; only saturation fails

Disabling the `<=2` saturated constraint in the exact joint MILP makes every one of the 97 exact5 sample failures feasible. Thus, within the 795-line stratified sample, there are **zero transport failures**: some proper 5-coloring always admits enough off-diagonal hits. The unresolved mathematical problem is therefore narrower than originally stated: prove/ classify saturation control, not transport existence.

Minimum achievable saturated-count distribution over the sample is:

- exactly valid at <=2: m6 171, m7 182, m8 186, m9 159;
- minimum 3: m6 6, m7 11, m8 10, m9 13;
- minimum 4: m6 9, m7 4, m8 4, m9 15;
- minimum 5: m6 1, m9 11;
- minimum 6: m7 2, m9 1;
- minimum 7: m6 2, m9 1;
- minimum 8: m6 4, m7 1;
- minimum 12: m6 2.

Most exceptions are near-misses (minimum 3–4). Severe exceptions occur mainly at m6 and have star-like low-cost structure. This suggests a natural hierarchy: generic theorem for minimum <=2; near-misses perhaps handled by relaxing saturated-count to a forest condition; severe star cases classified directly.

### m6 exception structure

All 24 exhaustive m6 hit exceptions have maximum vertex replication 4 or 5. Most are visibly near-star configurations: four or five triples/short blocks share a center, producing the exact chromatic-5 obstruction while forcing many outer vertices to be private. The two worst cases (`minsat=12`) are especially rigid: five triples share a center and the sixth triple is disjoint, with replication distribution either `(r1,r2,r5)=(9,2,1)` or `(11,1,1)` and cost only 12. Thus severe saturation failure is not a diffuse phenomenon; it is concentrated in low-cost near-star critical configurations.

This gives a practical classification principle: high maximum replication creates the chromatic obstruction but also creates many private outer vertices; high overlap among outer vertices reduces demand but requires additional cost/incidence. The borderline cases (`minsat=3/4`) are near-stars with one or two extra overlaps or larger blocks. A finite lemma can likely enumerate these replication patterns once `m` is fixed, without canonical enumeration of all configurations.

## Factorization-MAF structural assessment

The round-robin formulation is more promising than hit-transport as a universal structural theorem because of a exact incidence tradeoff. In a near-1-factorization of `K13`, the partners of each vertex across the non-idle rounds are precisely all other vertices. Thus, for a fixed vertex `v` and a color/round assignment, a hit in color `i` occurs exactly when the partner of `v` in the assigned round lies outside the color support `S_i` and the corresponding pair is uncovered. Vertices with high large-block replication have few uncovered incident pairs but also low demand; low-replication/private vertices have high demand but many potential partners. This is the desired inverse relation.

A technical correction to keep the model precise: pairs already covered inside large blocks are not completion edges and cannot themselves be colored. Their role is to lower the uncovered pair-degree demand, not to be embedded as colorable pair edges. The actual selectable edges in a large color `i` are uncovered factor edges disjoint from the color support `S_i`.

Useful simplification: because each round/factor is already a matching, one can select **all** valid factor edges in each assigned round; there is no additional within-color matching conflict. Therefore the MAF existence problem is purely the simultaneous round/color assignment problem of maximizing incident valid-edge counts, not a separate matching-search problem. For a pure-pair vertex in the support12 case, the individual existence question even becomes a small system-of-distinct-representatives problem: the other twelve vertices are in one-to-one correspondence with the twelve non-idle rounds, and each color `i` may use exactly the rounds whose partner lies outside `S_i`.

Main obstacle to a universal proof: hit requirements at different vertices are correlated through the same round assignment, and the final saturated-induced subgraph must be acyclic. Nevertheless the severe hit-schedule exceptions (near-star low-cost configurations) are exactly the cases to test first; if factorization-MAF handles them robustly, that is strong evidence for a small Hall/SDR plus replication-pattern proof. A plausible proof skeleton is:

1. classify low-replication demand vertices by replication `(r=0,1,2)`;
2. use support/cost inequalities to bound their number and incidence arrangement;
3. prove a round-system SDR lemma for each demand type;
4. handle the few near-star critical obstruction patterns separately;
5. verify acyclicity directly or strengthen the degree slack so saturated vertices are rare/structured.

## Non-strict modular-factor MAF is the right unifying target

The exact Lean/Fournier interface uses residual degree at most `13-k`; for exact5 this is 8, not 7. Thus hit-schedule and MAF have the same degree budget. The difference is only the saturated-set condition: hit-schedule demands at most two saturated vertices, whereas Fournier/MAF allows arbitrarily many provided the degree-8 induced residual graph is acyclic (leaf-removal/degeneracy-one form). This exactly explains why many hit failures have minimum saturated count 3–4 yet still admit MAF witnesses.

Independent check on one severe m6 near-star hit exception (`minsat=12` under hit scheduling) found a round-robin factor assignment with residual maximum 8, equality set of size 3, and equality-induced residual graph a forest (two edges). Prototype: `prototypes/modfactor_model.py`. Thus the rigid hit exceptions are not exceptional for non-strict modular-factor MAF.

Consequently the structural target should be refined to: prove that for the relevant triple-dominated configurations there exists a proper large-block coloring and an injective assignment of colors to K13 near-factors such that (i) residual degree is at most `13-k`, and (ii) equality vertices induce a forest. Strict residual `<=12-k` is stronger than needed and can fail even when the required MAF exists.

### Why a modular-factor theorem may be provable despite tight hit counts

Witness support patterns are often highly unbalanced (examples include `(12,6,6,3,3)`), so balanced-coloring arguments alone cannot explain success. Typically only about 6–8 valid factor edges are selected in total, hence only 12–18 hit incidences. This is tight compared with total demand, so pure averaging over random rounds is insufficient. The correct proof will likely need an extremal/local-search argument.

A promising contradiction mechanism is factor-switching. If an equality-saturated cycle (for example a triangle) survives, every edge of that cycle must either lie in one of the eight unused factors or be blocked because an endpoint belongs to the support of the color assigned to its factor. Otherwise the edge would already have been selected and would break saturation/cycle. Since only 5 of 13 factors are used, there are many possible local switches of a color to an unused factor. A no-MAF configuration would have to block all such switches simultaneously; intuitively this forces either a smaller large-block coloring (contradicting exact chromatic number) or a high-cost/high-overlap structure that lowers demand. This is analogous to Kempe-chain/local recoloring and is more plausible than a direct counting proof.

A second possible finite route is to compress the structural theorem to replication/support patterns. Low-demand vertices have `cdeg>=4`; positive-demand vertices have `cdeg<=3` and therefore lie in at most one large block/color. Thus all compatibility constraints are zero/one-forbidden-color constraints. The finite content may reduce to a small integer transport/SDR table indexed by `(cdeg type, owning color, support sizes)`, with near-star color-critical exceptions handled separately. This is much smaller than canonical configuration enumeration, but still requires a proof that geometric arrangement does not create additional obstructions beyond these aggregates.

## Fixed-factor CP-SAT prototype audit

`prototypes/test_fixed_modular_cp.py` is semantically close to the Lean MAF interface: candidate selected edges are restricted to core pair edges; large coloring is jointly optimized; factor assignment is fixed ordered `(0,1,2,3,4)`; all valid factor edges are selected; degree and saturated status are imposed in CP-SAT; forest is enforced by iterative cycle-blocking.

The cycle-blocking cut is directionally sound as a necessary cut, not merely a heuristic overconstraint: if a current saturated residual cycle has all its edges unselected and all its vertices saturated, any future solution with those same properties necessarily retains that cycle. Therefore a valid future solution must either select at least one cycle edge or desaturate at least one cycle vertex, exactly the disjunction added. It is not sufficient for global acyclicity, but iterating detected cycles is a standard valid cutting-plane loop. Thus failures mean timeout/search incompleteness, not proof of nonexistence.

This prototype is therefore good evidence for the structural tractability of modular-factor MAF. The observed rare fixed-factor failure should be interpreted as evidence that a universal fixed ordered factor set cannot be assumed without proof; it does not undermine the stronger five-subset theorem.

## Zero-saturation direct MAF for m11 triple-only

A stronger structural target emerged from direct CP experiments: for m11 triple-only candidates, it appears possible not merely to satisfy Fournier's equality-forest condition but to eliminate saturated vertices entirely. In `prototypes/test_zero_sat.py`, the direct MAF model was tightened from `5+residual<=13` to strict `5+residual<13`. The first 200 sample depth11 rows all solve quickly (200/200), using only 5–9 selected pair edges in total. The resulting witnesses pass the existing strict core validator; the equality/forest condition is vacuous.

This gives a much simpler theorem to attempt first. For m11 triple-only support13, `cdeg(v)=2r(v)` where `r(v)` is the number of incident triples. To make residual degree at most 7 it suffices to hit:
- degree-1/private triple vertices at least 3 times (pair degree 10);
- degree-2 vertices at least once (pair degree 8);
- no vertex of replication >=3.

Thus one only needs a small color-compatible subgraph `H` of core pair edges with lower degrees `(3 for r=1, 1 for r=2, 0 otherwise)`, then color its edges with five colors so that each color class is a matching and avoids the corresponding large-block support. Since low-replication vertices are forbidden in at most one or two colors, most candidate edges have several permissible colors. This is a dense-graph/list-edge-coloring problem rather than a transport/capacity problem or a global factorization problem.

The same argument applies to support12 after including the unique replication-zero vertex with requirement 5 hits (pair degree 12), but support13 is the cleanest first case.

### Low-low candidate restriction sharply separates support13/support12

A further experiment restricted selectable MAF edges to pairs whose endpoints both have replication <=2. Correctly, the degree baseline still uses all core pair edges; only candidates are restricted. On 1000 random full depth11 rows:

- support13: 783/790 solve zero-saturation using only low-low candidate edges;
- support12: 110/210 solve under the same restriction.

This is structurally natural. Support12 has a replication-zero vertex requiring five hits, so low-replication partners alone are often insufficient; support13 usually has enough degree1/2 vertices to serve as partners for each other. The rare support13 low-low failures have very few degree1/2 vertices (for example replication distributions `(r1,r2,r3)=(2,2,9)` or `(3,1,8)`). Thus the first proof target can be sharpened further: support13 plus enough low vertices may admit a purely low-low dense-graph argument; support12 and low-deficient support13 need controlled use of higher-replication partners.

### Zero-saturation mass stress tests and balanced coloring discovery

The direct zero-saturation CP test now has much stronger support:

- 10,000/10,000 random full depth11 canonical rows solve with zero saturated vertices (`residual<=7`); and
- all 6,139 rows with replication-based zero-demand `D0>=15` solve, including all three rows at the maximum observed `D0=18`.

Here `D0=5n0+3n1+n2` is the strict zero-saturation hit demand for triple-only rows: replication 0/1/2 vertices respectively need 5/3/1 hits. This is different from the weaker exact/forest (`residual<=8`) demand `4n0+2n1` quoted in the modular-factor scan. Full depth11 distribution of `D0` is:

```text
D0 6..18 counts:
6:554 7:6257 8:48296 9:163080 10:284568 11:297021
12:202237 13:90707 14:28476 15:5372 16:724 17:40 18:3
```

A crucial additional fact: every one of the 1,127,335 full depth11 rows has a proper exact5 coloring with color-class size at most3. Since `ceil(11/5)=3`, these are perfectly equitable colorings. If this can be proved structurally, every color support has size at most9, so every color has at least4 outside vertices. This gives positive candidate lower bounds: a replication-zero vertex has at least3 possible partners in every color, and a replication-one vertex has at least1 possible partner in every non-owned color even after excluding its two covered neighbors.

There is also a clean global slack identity. For low vertices (`r<=2`), available colors number `5-r`, while zero-saturation demand is `5-2r`; hence spare colors per vertex equal `r`. Summed over low vertices,

```text
sum_low (available colors) - sum_low (hit demand) = n1 + 2*n2.
```

Thus nonzero low-demand cases always have positive aggregate color slack. Separately, across all vertices the total number of vertex/color incidences outside the color supports is always `5*13-33=32` for support13 triple-only systems.

### Low-low edges are essential exactly in high-demand cases

Restricting candidates to low-low edges (both endpoints replication<=2) solves 783/790 support13 rows in a 1000-row random sample, but only 110/210 support12 rows. Support12 is special because the replication-zero vertex needs five hits, hence one in every color, and needs five distinct partners because pair edges cannot be duplicated. Its color-partner choice is literally an SDR/Hall problem for the five outside-support sets.

Conversely, disallowing all low-low edges solves only 504/1000 random rows and **0/6139** high-demand (`D0>=15`) rows. Therefore high-replication vertices cannot serve as universal passive partners. High-demand cases are precisely cases with many low vertices, and the proof must exploit the dense low-low candidate graph. This is the central density/deficiency tradeoff:

```text
many low vertices => large demand but dense low-low graph;
few low vertices => small demand and more high-replication partner capacity.
```

### Hall/deficiency formulation

Zero-saturation can be formulated exactly as a capacitated b-matching/f-factor problem in a color-split auxiliary graph. For each vertex `v` and color `c` such that `v` is outside the color-`c` large-block support, create a copy `(v,c)` with capacity1. Connect `(u,c)-(v,c)` when `uv` is an uncovered core pair edge. Choosing edges in this auxiliary graph automatically makes each color class a matching. The remaining requirement is aggregate degree at least `5-2r(v)` at copies of each low original vertex `v`; high vertices have no lower demand. Extra hits are harmless because they only reduce residual degree.

This is a standard degree-constrained subgraph shape, so a proof can use Hall/Tutte deficiency rather than explicitly constructing factorization. The key analytic task is to rule out deficient cuts using:

1. equitable color classes (`support<=9`);
2. the low-low density tradeoff;
3. distinct-partner/SDR constraints for replication-zero vertices; and
4. the aggregate slack identity `n1+2n2`.

This is currently the clearest route to a uniform m11 zero-saturation theorem. If proved, the forest condition is vacuous and no modular/factorization structure is needed.

### Correction to the proposed two-matching decomposition: r1 saturation

The two-stage matching idea is the right direction, but two stages alone are insufficient for the stated `<=2 saturated` target. In triple-only m11 rows:

- replication1 vertices have pair degree10. Two hits reduce residual only to8, so they are still saturated;
- replication2 vertices have pair degree8. One hit is needed to become non-saturated;
- replication0 vertices have pair degree12. Four hits reach residual8 but remain saturated; five are needed for non-saturation.

Thus the correct small b-matching target for support13 is not “two hits for every r1”. Choose at most two exempt saturated vertices. Then target degrees are:

```text
non-exempt r1: 3 hits; exempt r1: 2 hits
non-exempt r2: 1 hit;  exempt r2: 0 hits
```

For support12, non-exempt/exempt r0 would be 5/4 hits, but r0 is best treated separately. This is exactly zero-saturation with a deficiency of at most two hit incidences. Actual optimized witnesses confirm the pattern: in a q=3 example, two r1 vertices receive3 hits, one r1 receives2 and is saturated, and one r2 is uncovered and saturated.

Optimized direct witnesses are very small: in a 200-row random sample they use3–7 edges total, usually5. Their underlying graphs are typically trees or small unicyclic components, and selected endpoints are overwhelmingly low-low. This strongly supports a small b-matching plus list-edge-coloring lemma, but the lemma must use the corrected degree targets above.

### Corrected candidate-restriction experiments

An initial low-low restriction experiment was invalid because filtering candidate edges also incorrectly lowered the degree baseline. After correcting this (all core pair edges determine `pd`; only low-low edges are selectable), low-low candidates still solve:

- random full depth11 rows: 789/790 support13 and 194/210 support12;
- all 6,139 high-zero-demand rows (`D0>=15`): 6,139/6,139.

Failures are concentrated in low-demand support12 rows with only about three low vertices, where high-replication partners are naturally needed. This is the expected density/demand tradeoff rather than a contradiction.

If candidates are widened to allow endpoints of replication at most3, then corrected joint CP solves:

- random full depth11 rows: 1000/1000;
- high-zero-demand rows: 6139/6139.

So replication4/5 vertices appear unnecessary as partners in all tested cases. This is valuable for list coloring because replication3 vertices still have two initially available colors, while replication4/5 vertices are tightly constrained or useless.

### Refined first structural lemma

A promising precise target for support13/m11 is:

```text
In the uncovered low/safe pair graph, find a small subgraph H such that
 deg_H(v) >= 3 for all but at most two replication1 vertices,
 deg_H(v) >= 2 for the exempt replication1 vertices,
 deg_H(v) >= 1 for all non-exempt replication2 vertices,
and H admits a proper edge-coloring in five colors where color c may be used
on uv only if neither endpoint owns a large block of color c.
```

It may be necessary to allow replication3 partners in low-deficient cases. The list sizes for low-low edges are favorable independent of the large coloring support sizes:

```text
r1-r1: at least3 available colors
r1-r2: at least2
r2-r2: at least1
```

However, once non-exempt r1 degree becomes3, naive greedy list-coloring is no longer automatic. This is now the core remaining combinatorial problem. Joint choice/recoloring of the proper large-block coloring is essential and should be part of the lemma, not an afterthought.

### Sharp empirical low-count threshold for low-low-only constructions

A stratified sample over all 56 observed `(support, q, r2)` replication categories (30 rows/category where available, 1557 rows total) gives a very clean threshold for corrected `<=2sat` CP using only low-low candidates:

- support12: if `q+r2<=3`, 0/180 solve; if `q+r2>=4`, all sampled rows solve.
- support13: `(q,r2)=(3,0)` (`low=3`) gives0/30; `low=4` gives86/90; `low>=5` gives all sampled rows (hundreds/hundreds).

This threshold has a simple degree explanation. Counting the replication-zero vertex as low in support12:

- support12 has total low count `1+q+r2`. An r0 vertex needs at least4 hits even if it is one of the exempt saturated vertices. Within a low-low graph on `1+q+r2` vertices it can have at most `q+r2` incident low-low edges, so `q+r2>=4` is necessary. The sample says this necessary condition is also essentially sufficient.
- support13 has no r0. With only three low vertices, a non-exempt r1 cannot receive three distinct low-low hits because its maximum low-low degree is2. With four low vertices this becomes barely possible, and with five or more the dense low-low construction appears robust.

Thus the proof can split sharply:

```text
high-low-count cases: pure low-low small b-matching;
low-deficient cases: very small demand, use replication3/medium partners.
```

For support13 and low count at least6, the crude degree bounds already give every r1 at least3 low-low neighbors and every r2 at least1 low-low neighbor. The remaining problem is not coverage but selecting/coloring the edges without creating high-degree list-coloring obstructions. For low count5 or borderline4, a deficiency argument is needed. For support12 the r0 star requirement is the dominant constraint.

### Adaptive matching engine: useful backend, but raw capacity form misses high-demand cases

The upstream Lean lemma `exists_adaptive_matchings` is potentially a major backend. If colors are used as the five steps and `F c` is the color-`c` support, it constructs edge-disjoint color matchings directly; no separate list-edge-coloring theorem is needed. However, its capacity hypothesis

```text
|A_c| + |S_c| <= C
```

is only a sufficient transport condition. It charges every target vertex separately, whereas one selected pair edge can hit two target vertices. Consequently the raw capacitated allocation model misses exactly the high-demand low-low cases.

I implemented a joint proper-coloring + allocation CP model. With balanced coloring enforced and `C=9` (matching residual cap8):

- ordinary base degree allocation (`residual<=8`, ignoring saturation) is feasible in 999/1000 random depth11 rows;
- strengthened `<=2sat` allocation is feasible in 991/1000 random rows;
- the same strengthened allocation is feasible in **0/6139** high-zero-demand rows (`D0>=15`).

The last point is not a MAF obstruction—direct low-low CP solves all those rows. It is a boundary of the crude adaptive-capacity sufficient condition. Aggregate capacity explains it: balanced disjoint triple supports have total support size near33, so total vertex-charged allocation capacity is only about `45-33=12`, while corrected `<=2sat` hit incidence demand can approach16.

Therefore the best use of `exists_adaptive_matchings` is not the raw capacity corollary. The right structural target is a refined sequential degree/deficiency allocation:

```text
choose target sets A_c outside S_c so that, in the remaining compatible
pair graph at step c, every v in A_c has outside-support degree at least |A_c|;
then the existing matching-covering theorem realizes the color-c matching.
```

This refined form preserves the main advantage of the adaptive engine (no separate list edge coloring) while allowing one edge to cover two low target vertices. The compatible-degree scan reported by the main session is evidence for exactly this refinement. Raw capacity exceptions and high-demand rows should not be treated as exceptional MAF cases; they are motivation for the stronger degree-based allocation lemma.

### Edge-incidence capacity is a much better allocation model than vertex-charged adaptive capacity

Balanced exact5 colorings of 11 triples have only three possible class-size partitions:

```text
(3,2,2,2,2), (3,3,2,2,1), (3,3,3,1,1)
```

Because same-color triples are disjoint, support sizes are exactly `3t`, so outside-set sizes are fixed:

```text
t=1 -> 10 outside vertices -> at most5 matching edges / 10 hit incidences
t=2 -> 7 outside vertices  -> at most3 matching edges / 6 hit incidences
t=3 -> 4 outside vertices  -> at most2 matching edges / 4 hit incidences
```

This gives a cleaner edge-incidence transportation model: assign each needed hit `(v,c)` to a color not incident at `v`, with color capacity 10/6/4 according to its class size. Unlike raw adaptive capacity, this model credits the fact that one edge can hit two target vertices.

Using this model with joint balanced coloring and the corrected `<=2sat` demand (non-exempt residual<=7, exempt residual<=8), CP feasibility is:

- random full depth11 rows: 1000/1000;
- high-zero-demand rows (`D0>=15`): 6139/6139.

Thus incidence-capacity allocation is a plausible universal intermediate theorem, whereas raw adaptive vertex-capacity is not. The remaining proof splits into two distinct parts:

1. prove existence of a balanced coloring and a feasible incidence-capacity allocation (a Hall/max-flow problem driven by the replication/color-availability tradeoff); and
2. realize each color's assigned hit incidences by an actual matching in its outside-support pair graph, adaptively avoiding previously used pair edges.

The first part is now much more credible because total small-color capacity is large: case `(3,2,2,2,2)` already gives24 incidences from the four size2 colors alone, while maximum corrected demand is about16. The second part is where low-low density and safe partners remain essential.

A further useful exact-density observation: in a size2 color class, the outside set has7 vertices. An outside replication1 vertex has at most2 covered neighbors total, hence at least4 uncovered partners among the other6 outside vertices; a replication2 vertex has at least2. Thus small color classes have dense color-specific candidate graphs. Size1 classes are even denser. Size3 classes have only4 outside vertices and can often be treated as spare/exceptional capacity rather than primary capacity.

### A proof-quality support12 hub lemma: rainbow 4-star is unconditional modulo balanced coloring

There is now a simple Hall argument for the dominant support12 obstruction. Assume a balanced proper coloring of the 11 triples, so every color class has at most3 triples. Since same-color triples are disjoint, a class with `t` triples has support size exactly `3t<=9`. Let `z` be the replication-zero vertex.

For each color `c`, define the possible hub partners `P_c` as the vertices other than `z` outside the color-`c` support. Then

```text
|P_c| = 13 - 3t_c - 1 >= 3.
```

Every edge `zu` with `u in P_c` is valid in color `c`: `z` is outside every support because its replication is0. Moreover, because `z` is in no triple, every `zu` is an uncovered pair edge. Empirically all such hub edges are core edges in tested support12 rows; this should be a separate easy core lemma.

Hall holds for any choice of four colors:

- for up to3 colors, the union of partner sets has size at least3 because each individual set does;
- for4 colors, if the union had size at most3, all four sets would have to equal the same3 vertices. The other `12-3=9` support vertices would then lie in the support of all four colors, hence have replication at least4. That alone would contribute at least `9*4=36` large-block vertex incidences, contradicting the total `11*3=33`.

Therefore the partner sets have an SDR for some/every choice of four colors. This gives four distinct partners `u_c` and four valid hub edges `z u_c` in four distinct colors. Consequently:

```text
support12 hub lemma: after balanced coloring, z can always receive4 hits
using a rainbow 4-star with distinct partners.
```

This is exactly enough for residual degree `12-4=8`; `z` becomes the one allowed saturated vertex. No transport capacity or list-coloring is needed for this step. A fifth hit would make z non-saturated, but the corresponding 5-color Hall statement is not unconditional and can be treated as a stronger optional case.

The residual problem after the hub star is much smaller. Each chosen partner receives one hit; if partners can be chosen among r1/r2 vertices this covers substantial residual demand. Low-deficient cases have fewer low vertices but also less residual demand, so high-replication partners are acceptable. This is now the preferred support12 proof architecture:

```text
balanced coloring -> rainbow 4-star hub -> residual low-low/safe matching with at most one further saturated vertex.
```

The Hall argument above is short enough to be directly formalizable once balanced coloring and the core-hub-edge lemma are available.

### Proof of the balanced-coloring lemma for m11 triple-only systems

The equitable-coloring fact does not need computational enumeration; it has a short proof.

Let the 11 triples be properly colored with five colors. Because same-color triples are pairwise disjoint and there are only13 vertices, no color class can contain5 or more triples: five disjoint triples would require15 vertices. Hence the largest color class has size at most4. If all classes have size at most3, the coloring is already balanced.

Otherwise choose a color class `A` of size4. The remaining7 triples are distributed among the other four nonempty color classes, so at least one of those classes is a singleton `{Y}`. The four triples in `A` are pairwise disjoint. Since `Y` has only three vertices, it can meet at most three of those four disjoint triples. Therefore some `X in A` is disjoint from `Y`. Move `X` from color `A` to the singleton color of `Y`. The coloring remains proper, the size of `A` drops to3, and the singleton class becomes size2. Repeating this operation removes every size4 class.

Thus every m11 triple-only exact5 configuration has a proper 5-coloring with color class sizes at most3. Exactness forces all five colors to be used, so the only possible class-size partitions are

```text
(3,2,2,2,2), (3,3,2,2,1), (3,3,3,1,1).
```

Consequently the support sizes are exactly multiples of3 as previously used: size1/2/3 classes have support3/6/9 and outside-set sizes10/7/4. This removes the largest unproved coloring assumption from both the support13 low-low framework and the support12 rainbow-hub framework.

### Proof-quality replication bounds from pair counting

A simple pair-counting argument gives sharp upper bounds on the number of replication1 (private) vertices, with no chromatic or enumerative assumption.

Let `q` be the number of private vertices and let `N` be the number of non-private support vertices. In each triple write `p_B` for the number of private vertices in that triple. Then `Σ_B p_B=q`, because each private vertex occurs exactly once. The number of non-private/non-private co-occurrences inside triples is minimized by spreading the private incidences as evenly as possible. Direct minimization over `p_B∈{0,1,2,3}` gives:

```text
q=6 -> minimum nonprivate co-occurrences 21
q=7 -> minimum 19
```

But linearity implies every pair of the `N` non-private vertices co-occurs in at most one triple, so the total number of such co-occurrences is at most `C(N,2)`.

- support13: `N=13-q`. If `q=7`, lower bound19 exceeds `C(6,2)=15`; hence `q<=6`. At `q=6`, the two sides are both21, so extremal q6 configurations are extremely rigid: six triples contain exactly one private vertex, five contain none, and every pair of the seven non-private vertices co-occurs exactly once.
- support12: `N=12-q`. If `q=5`, lower bound23 exceeds `C(7,2)=21`; hence `q<=4`.

These exactly match the full canonical scan maxima. Together with the elementary replication bound `r<=5` (all triples through one vertex pairwise intersect and need distinct colors), this gives useful arithmetic constraints for the allocation min-cut proof.

Incidence arithmetic also gives low-count constraints. If `s` is the number of replication2 vertices and high vertices have replication3–5, then feasibility of `Σ r=33` with high vertices in `[3,5]` yields finite possible `(q,s)` ranges. For support13 with `q<=6`, these give `q+s<=10`, matching the observed maximum. For support12 the same arithmetic permits `q+s<=9`, while the scan maximum is8; this residual gap is one of the joint replication constraints still needing a sharper proof. The remaining allocation margin issue is concentrated in the `(3,3,3,1,1)` color partition for joint `(q,s)` extremes; that case needs either a sharper pair-counting inequality or a partition-dependent argument.

### Zero-incidence allocation: finite arithmetic proof sketch

The allocation layer now has a proof-quality finite arithmetic core, independent of canonical row enumeration. It concerns only hit-incidence assignment, not yet matching realization.

#### Replication-category classification

Let `q` be the number of replication1 vertices, `s` replication2, and `h` replication3–5. The following facts are structural:

1. `r<=5`: triples through one vertex pairwise intersect and hence receive distinct colors in any proper5 coloring.
2. Pair counting gives `q<=6` on support13 and `q<=4` on support12, as above.
3. Extremal missing-pair arguments sharpen the joint bounds:
   - support13, `q=6`: equality forces every pair of the seven non-private vertices to co-occur. A replication2 vertex has only two incident triples, hence at most4 distinct neighbors, but would need6; therefore `s=0`.
   - support12, `q=4`: there are eight non-private vertices and at most3 missing non-private pairs. Each replication2 vertex misses at least3 of the other7; two such vertices would force at least5 distinct missing edges. Therefore `s<=1`.
4. Incident-set packing: if the high vertices have replications `r_1,...,r_h`, their incident triple sets are subsets of the11 triples and pairwise intersect in at most one triple. Hence
   `Σ r_i - C(h,2) <= 11`.
5. Total incidence is `q+2s+Σr_i=33`.

Finite arithmetic over these constraints gives exactly the observed category table:

```text
support13:
q=0: s=6..10
q=1: s=4..9
q=2: s=2..7
q=3: s=0..5
q=4: s=0..4
q=5: s=0..2
q=6: s=0

support12:
q=0: s=3..8
q=1: s=1..6
q=2: s=0..5
q=3: s=0..3
q=4: s=0..1
```

This matches all56 categories in the full canonical scan, but the derivation above uses only linearity, coloring degree, and incidence/packing arithmetic.

#### Max-flow cut calculation

Use zero-saturation hit demands `h_0=5,h_1=3,h_2=1` (support12 can only make the r0 case easier after the hub). For a cut with `y` color vertices on the source side, a replication-`r` vertex has at least `max(0,5-r-y)` available colors outside that set. Thus its net contribution is at least

```text
max(0,5-r-y)-h_r.
```

The minimum margins over the finite category table are nonnegative for every balanced color partition:

```text
support13
(3,2,2,2,2): y margins 0,4,4,4,4,10
(3,3,2,2,1): y margins 0,4,2,2,2,12
(3,3,3,1,1): y margins 0,4,2,0,4,14

support12
(3,2,2,2,2): y margins 0,3,4,4,5,10
(3,3,2,2,1): y margins 0,3,2,2,3,12
(3,3,3,1,1): y margins 0,3,2,0,5,14
```

Therefore every cut has capacity at least the total demand. By max-flow/min-cut there is an integer assignment of every required hit incidence to a color not incident at the vertex, respecting per-color incidence capacities 10/6/4. Computation agrees: balanced zero-incidence allocation is feasible for 200/200 random depth11 rows and all6139 high-zero-demand rows.

Important limitation: 10/6/4 are only outside-size upper capacities. They do **not** by themselves prove that those incidences can be realized by matchings. Indeed, in arbitrary fixed balanced colorings the maximum uncovered matching outside a color support is sometimes deficient (especially size3 classes). The next proof layer must exploit that assigned target vertices are low-replication, or choose the coloring/allocation to realize them.

### k>5 absorber-color observation

The MAF existential permits `k>5`. With `k=6`, one color is completely free of large-block avoidance. Zero-residual targets become `(r0,r1,r2)=(5,4,2)`. A single free-color hit on every low vertex reduces the constrained-color residual demand exactly to the k=5 targets `(4,3,1)` for support12 hubs, or `(r1,r2)=(3,1)` on support13. More generally extra free colors can absorb difficult vertices/edges before the constrained five colors are used. This makes free colors structurally valuable even though total demand increases. Any structural theorem should quantify over `k` rather than fixing k=5.

### k-refinement tradeoff and Galvin calibration

For triple-only m11, full pair degree is `12-2r`. If `k` colors are used and zero-saturation means residual `<=12-k`, the exact hit demand at replication `r` is

```text
max(0, k-2r).
```

Thus increasing `k` does not only increase r1/r2 demand; from `k>=7` it also activates replication3 vertices, and from `k>=9` replication4 vertices. Full-scan total-demand distributions are:

```text
k5: max18, mean10.74
k6: max24, mean17.15
k7: max32, mean27.94
k8: values38/40/42 only, mean38.73
k9: values51/52/53
k10: constant64
k11: constant77
```

So k8 is not a small-hit regime; its advantage is purely geometric/list slack. A k8 zero-saturated solution typically needs at least19 edges.

Refinement itself is free: any independent color class can be split, so one may use eight color classes of sizes `(2,2,2,1,1,1,1,1)` after a proper5 coloring. The choice of which disjoint triples are paired is an important structural degree of freedom.

Preliminary witness analysis warns against overcommitting to the simple Galvin/BKW route. In 20 random k8 zero-saturated CP witnesses:

- none of the optimized hit graphs was bipartite;
- most edges violated the local BKW list-size condition;
- endpoint degrees often reached7–8 because extra hits are beneficial;
- color profiles were not always the ideal `(2,2,2,1,1,1,1,1)`.

The obstruction is fundamental, not just numerical. Since r1 demand at k8 is6, any edge incident to a degree6 r1 vertex must have list size at least6 for direct Galvin/BKW use. An r1-r3 edge has list size at most5 even with maximal ownership overlap, so it is categorically excluded. Thus strict Galvin would force all r1 hits into r1-r1 or specially color-aligned r1-r2 edges, which is unrealistic for low-q categories. The correct interpretation is narrower: bipartite/Galvin may help a subproblem, but cannot be the whole universal construction.

A useful equivalent formulation is residual edge-coloring: color enough uncovered pair edges with color-compatible matchings so every vertex has at most `13-k` uncolored pair degree. This avoids predetermining exact hit degrees and naturally allows extra hits.

### k8 singleton-backbone decomposition (current strongest structural route)

A new computational/structural decomposition substantially reduces the m11 problem.

Use a proper8 coloring with profile `(2,2,2,1,1,1,1,1)`: three paired colors and five singleton colors. Such refinements are free in principle because splitting independent color classes preserves properness; the structural choice is which three disjoint pairs of triples form the paired colors.

The proposed **singleton backbone lemma** is:

> It is possible to choose the refinement and edge-disjoint pair-edge matchings in the five singleton colors so that:
>
> - every replication2 vertex receives at least4 hits;
> - every replication3 vertex receives at least2 hits;
> - every replication1 vertex is hit in every singleton color not incident to it.

If this holds, all r2/r3 demand for k8 zero-saturation is already satisfied. An r1 vertex needs6 hits total. It receives5 singleton hits if its unique incident triple is in a paired color, and4 if that triple is singleton. Hence the entire remaining problem is only:

> use the three paired colors to give each r1 vertex one or two additional hits, while avoiding backbone edges.

Thus the large colored b-matching problem reduces to a tiny residual patching problem of at most about `q` to `2q` hit incidences, `q<=6`.

Computational status of the exact backbone CP model:

- 100/100 random depth11 rows feasible;
- 6139/6139 high-zero-demand rows feasible;
- backbone size typically16–22 edges;
- endpoint types are dominated by r2-r3, r2-r2, r1-r3, and r1-r2; r1-r1 is rare, so r2/r3 vertices act as the main reservoir.

This is not yet a proof, but it is a much more structured target than direct k5/k8 MAF. The two natural proof layers are:

1. **Backbone matching-packing lemma** in five dense outside-triple graphs;
2. **Paired finish lemma**, a small list/matching problem involving only r1 vertices and three size2 color classes.

Important caveat: singleton-only coverage is not enough. In stress rows the demand-capped deficit is typically4–7 incidences, but this is expected and aligns with the unavoidable paired-color demand of r1 vertices. The exact backbone model above already accounts for that split.

### Two-stage backbone/finish validation

The backbone decomposition is not merely independently feasible: after fixing the singleton backbone witness, a second small CP model using only the three paired colors was able to finish every residual r1 demand while avoiding all backbone edges.

Current validation:

- 100/100 random depth11 rows: backbone + paired finish feasible;
- 500/500 high-zero-demand rows: backbone + paired finish feasible;
- in minimized refinements, at most one r1 vertex owns a singleton triple in all500 high rows; hence residual paired demand is at most about `q+1<=7` incidences there.

This makes the paired finish lemma genuinely small. Its structure is especially simple: for each paired color the allowable edges are just the uncovered pairs inside the seven vertices outside the two disjoint triples. An r1 vertex belongs to at most one paired triple, so at least two of the three paired colors are available to it. In each available paired color it has at least4 uncovered potential partners before backbone avoidance. Backbone edges remove at most5 incident edges total, spread over at least2 available colors.

A plausible proof split is therefore:

1. prove the backbone packing lemma in dense singleton outside graphs;
2. prove a tiny two/three-color deficiency matching lemma for the remaining r1 vertices.

For the backbone, sequential density is promising: in a singleton color the outside graph has10 vertices, and r1/r2/r3 vertices have initial uncovered degrees at least7/5/3 within it. Even after as many as4 earlier color matchings, an r1 vertex retains at least3 potential partners. The obstruction is matching/Hall structure, not raw degree.

### Unified fixed-distinct k12 edge-coloring target (current best global formulation)

The high-k experiments collapse the m9–m11 structural problem into a single clean theorem candidate:

> Let `B_1,...,B_m` be the large blocks (`m<=11`) of a 13-point low-m triple/quadruple configuration, and let `G` be the uncovered pair graph. Then `G` has a proper edge coloring with12 colors in which color `i` is forbidden on every pair edge touching `B_i` (`1<=i<=m`); the remaining `12-m` colors are unrestricted.

If true, take all large blocks with distinct colors and color **all** core pair edges. The MAF residual is empty, so degree and forest conditions are trivial. No exact5, criticality, balanced coloring, or canonical enumeration assumption is needed.

Equivalent k11 form for m11: leave a near-perfect matching uncolored with the11 block colors and use the twelfth/free color for it. Computationally the two forms behave the same.

For triple-only rows the edge-count/capacity heuristic is very favorable:

```text
m11: 45 pair edges, color capacity55 (11 x outside-triple matching size5)
m10 triples: 48 edges, capacity56 plus one free color
m9 triples: 51 edges, capacity57 plus two free colors
```

For m11/support13 exact5 rows, independently reproduced here:

- fixed-distinct k11 residual<=1: 100/100 random and 6139/6139 high-zero rows feasible;
- every optimum witness uses exactly39 edges, as forced by the degree count;
- fixed-distinct k12 full coloring: 100/100 random rows feasible;
- residual pattern in k11 witnesses is always twelve vertices of degree1 and one of degree0, i.e. a near-perfect matching.

Most importantly, the theorem does not appear to depend on exact5: in 500/500 randomly generated linear systems of11 triples on13 points (not selected for exactness/chromatic criticality), fixed-distinct k11 was still feasible. This strongly supports a universal small-n edge-coloring theorem.

For support12 there is an especially rigid reformulation. The replication-zero vertex `z` has pair degree12, so all12 colors occur on its star. If `z y_c` has color `c`, then color `c` must form a near-perfect matching on the other11 support vertices avoiding `y_c` (and avoiding block `B_c` when `c` is a block color). Thus the support12 case is a structured round-robin/one-factorization completion problem around the universal hub.

No direct literature theorem was found that applies verbatim. Vertex/edge-dependent forbidden colors make the problem list-edge-coloring-like, so a generic Vizing+2 theorem is false/unsupported. The relevant literature is on restricted/precolored edge colorings of complete graphs, but the present result needs the specific complement-of-linear-space structure.

This is now the highest-value structural target. If proved, it subsumes the singleton-backbone route for low-m and removes the need for exact5 terminal enumeration in the affected leaves.

### BKW bipartite-cut decomposition (current best proof route)

A promising alternative to a direct forbidden-Vizing fan is to split the pair graph by a vertex cut, color crossing edges with the Borodin--Kostochka--Woodall local list-edge theorem for bipartite graphs, then finish the two small internal parts.

For triple-only full pair graphs, if `q(v)` denotes same-side degree and `a,b` are endpoint replications, BKW's local condition for a crossing edge is automatically satisfied at the higher-replication endpoint and requires at the lower-replication endpoint:

```text
q(lower-replication endpoint) >= |a-b|.
```

Computational status:

- In 150/150 random m11 exact5 rows, a balanced 6/7 cut satisfying every crossing-edge BKW inequality exists; moreover a two-stage CP test coloring first crossing edges and then internal edges succeeds in all 150 rows.
- The same two-stage test succeeds in 100/100 randomly generated linear 11-triple systems not selected for exact5/chromaticity.
- In targeted support12 exact5 samples, all 50/50 rows had many balanced valid cuts (thousands), but this conflicts with an independent report of 69/100 and needs semantic reconciliation (full pair graph vs core graph/cut balance).
- For rows with highest random-cut expected badness, exhaustive counts still show roughly1500/1716 balanced cuts are valid; bad cuts cluster because the same low-side vertex concentration makes several edges bad together.
- Simple replication-parity cuts already satisfy the condition in 43/50 random rows, suggesting a small repair/alteration lemma may suffice.

Important warning: the naive general forbidden-Vizing theorem is false. Counterexamples exist even when `d(v)+#forbidden(v)<k`, edge lists are nonempty, and every forbidden color class is independent. Any proof must use the dense linear-packing geometry or the exact `ld=2l-2` identity, not just vertex slack.

Current proof decomposition:

1. **Cut lemma.** Every relevant triple-only packing has a balanced cut satisfying the local BKW inequalities.
2. **Crossing lemma.** Apply/port BKW local list-edge-coloring for the bipartite crossing graph.
3. **Internal completion lemma.** Finish internal edges on the two sides of at most7 vertices using colors still absent at endpoints; smallness may permit a finite extension lemma or custom recoloring.
4. **Reverse-SDR/fixed-label bridge.** Convert the coloring into MAF input as specified in `reverse_sdr_bridge_spec.md`.

The fixed-label formulation is equivalent up to color permutation. For m<11 the extra `11-m` colors are unrestricted absorber colors and only make these lemmas easier.

### Proof-grade probabilistic cut lemma (new)

For triple-only low-m configurations with 11 triples on 13 points, the balanced-cut existence lemma has a short exact counting proof. This does **not** use exact5 or chromaticity.

Let every vertex replication be `r(v)`. In the full uncovered pair graph,

```text
d(v) = 12 - 2r(v),     sum_v r(v) = 33.
```

Choose a uniformly random balanced cut of the 13 vertices with side sizes 6 and 7. For a pair edge `uv` with replications `a<b`, the BKW condition can fail only if the lower-replication endpoint has fewer than `b-a` same-side pair-neighbors. Call such an edge potentially bad (this ignores whether `uv` itself is crossing, so it only overestimates the probability).

For fixed endpoint type `(a,b)`, if the lower endpoint lies in the size-6 side there are 5 other same-side slots; if in the size-7 side there are 6. Thus its same-side neighbor count is hypergeometric. Evaluating the finite table gives nonzero probabilities only for

```text
(1,5): 10/143
(2,4): 2/429
(2,5): 37/429
(3,4): 7/1716
(3,5): 133/1716
(4,5): 7/143
```

and possibly types involving replication6; but a replication6 vertex has pair degree `12-12=0`, hence is incident with no pair edge at all. Types `(0,r)` are also irrelevant: a replication0 vertex has degree12 and in a balanced cut always has at least5 same-side neighbors, while no endpoint of a pair edge has replication6.

Charge every potentially bad edge to its higher-replication endpoint:

- a replication5 vertex has degree2, so contributes at most `2*(37/429)=74/429` in expectation;
- a replication4 vertex has degree4 and, after excluding edges already charged to replication5 endpoints, contributes at most `4*(2/429)=8/429`.

If `x4,x5` are the numbers of replication4/5 vertices, then

```text
E[#potentially bad edges] <= (74/429)x5 + (8/429)x4.
```

For support13 every vertex has replication at least1, so

```text
33 = sum r(v) >= 5x5 + 4x4 + (13-x5-x4)
    = 13 + 4x5 + 3x4,
```

hence `4x5+3x4<=20`. Since the `x5` coefficient dominates the `x4` coefficient per unit constraint,

```text
E <= (74/429)*(20/4) = 370/429 < 1.
```

For support12 there are only12 positive-support vertices (one replication0 vertex), giving `4x5+3x4<=21` and

```text
E <= (74/429)*(21/4) = 259/286 < 1.
```

Therefore in both cases some balanced cut has **zero** potentially bad edges. Along that cut every crossing edge satisfies the local degree-list inequality required by Borodin--Kostochka--Woodall.

This reduces the first structural leg of the k12/k13 program to a proved finite hypergeometric estimate. The remaining hard parts are the BKW crossing theorem itself and the internal completion lemma on the two sides of size at most7.

### k=13 strengthening of the cut lemma

Residual-empty MAF permits `k=13`, not just12. With 11 distinct large-block colors there are two unrestricted spare colors. For fixed block-distinct lists, an edge of endpoint replications `(a,b)` then has list size `13-a-b` instead of `12-a-b`. The BKW inequality at the lower-replication endpoint becomes

```text
q >= b-a-1
```

rather than `q >= b-a`. Recomputing the same hypergeometric table leaves only two nonzero potentially-bad types:

```text
(2,5): 2/429
(3,5): 7/1716
```

Every such edge can be charged to its replication5 endpoint. A replication5 vertex has pair degree2, so its contribution is at most `2*(2/429)=4/429`. The support constraints give `4x5+3x4<=20` for support13 and `<=21` for support12, hence

```text
support13:  E <= (4/429)*(20/4) = 20/429 < 1
support12:  E <= (4/429)*(21/4) = 7/143 < 1.
```

Thus the cut lemma becomes substantially easier in the natural k13 residual-empty formulation. Empirically many rows have every balanced cut valid; where they do not, valid cuts still number in the hundreds or thousands. The best valid cuts typically leave only13–15 internal edges with internal maximum degree4–5.

### Internal-completion leads

Two small-graph list-edge-coloring results are potentially useful for the internal sides (each at most7 vertices):

- Häggkvist–Janssen: `chi'_l(K_n) <= n`; in particular `K7` is 7-edge-choosable, so every subgraph of a 7-vertex side is 7-edge-choosable.
- Juvan–Mohar–Skrekovski: simple subcubic graphs are `10/3`-edge-choosable; in particular edges with lists of size4 outside a max-degree-2 part are colorable.

Computational cut refinement: in 100/100 random m11 exact5 rows there exists a balanced cut satisfying the k13 BKW crossing inequalities **and** such that every internal edge has initial list size at least7. Thus the K7 theorem is a plausible completion tool if cross/internal color-use coupling can be controlled.

A second useful observation: one or two unrestricted spare-color matchings can strip many internal edges before the difficult coloring step. In random samples, after two disjoint maximum matchings the leftover internal graph usually has only4–6 edges and maximum degree2–3, bringing it into the subcubic regime. After one matching the leftover is usually max degree3. This stripping does not improve intrinsic slack, but it reduces the finite completion problem.

The coupling issue is now the main obstruction: coloring internal edges first can consume colors needed for the tight BKW inequality on crossing edges, and coloring crossing first can consume colors needed by K7/subcubic completion. A rigid palette split (crossing10 colors/internal3) is usually infeasible, so the proof needs either a coupled list theorem, localized recoloring/fan argument, or a finite structural lemma exploiting the dense block-generated forbidden patterns.

### Precolouring-extension perspective

Edwards–Girão–van den Heuvel–Kang–Puleo–Sereni, *Extension from Precoloured Sets of Edges*, gives two highly relevant quantitatives:

- Theorem15: in a bipartite multigraph of maximum degree Δ, any proper precolouring with precoloured degree at most k extends using palette Δ+k.
- Theorem16: in a general multigraph, palette floor(3Δ/2+k/2) suffices.
- Theorem18 (BKW general local theorem): arbitrary multigraphs are f-edge-choosable for `f(uv)=max(d(u),d(v))+floor(min(d(u),d(v))/2)`.

Direct application of Theorem18 to the full core pair graph is insufficient: for support13 triple-only, r1/r1 edges have degree10 and list11, while f=15. Even stripping universal matchings does not improve the relevant tradeoff because every stripped color covering a vertex is also removed from later lists.

However Theorem15 explains why the crossing/internal decomposition is quantitatively close. In random valid cuts, `(max crossing degree, max internal degree)` is typically `(6,4)` or `(7,5)`, so their sum is only9–12, leaving1–4 slack within palette13. The missing ingredient is not raw palette count but forbidden-color/list coupling: internal colors are necessarily allowed at their endpoints and therefore can consume colors needed in crossing-edge lists.

Useful extra measurements/observations:

- Best achievable minimum BKW slack over balanced valid cuts is 3 or4 in all tested exact5 and random non-exact5 rows. Thus a stronger structural cut theorem with slack3 may be true, although simple expectation counting only proves slack1 and fails for slack2/3.
- If internal edges on both sides can be colored using the *same small color set* of size s, then a crossing edge loses at most s colors rather than q_u+q_v. If s=3–4 and cut slack is at least that, internal-first followed by BKW crossing becomes rigorous. This is currently the most promising uncoupling idea.
- After stripping universal spare matchings, residual internal graphs are often subcubic; Juvan–Mohar–Skrekovski gives a strong list theorem in the subcubic regime. The remaining question is whether the internal color palette can be globally compressed to3–4 colors while respecting block-generated forbidden lists.

### Round-robin/template route

The round-robin bridge is sound. A proper 13-edge-coloring of `K13` restricted to all uncovered pair edges is automatically proper. If every large block `B` is assigned a distinct color absent at every vertex of `B`, then inserting the large blocks preserves properness. This is exactly the reverse-SDR interface; there is no hidden need for MAF, core peeling, forest arguments, or palette-disjointness.

Important structural reformulation: in a 13-color 1-factorization of odd `K13`, each color class is a near-perfect matching missing exactly one vertex. A color is safe for a block `B` iff every edge of that color incident with `B` is covered inside some large block. For an isolated triple considered alone, this would force two vertices to be matched in that color and the third to be the missed vertex. Under the cyclic round-robin template, after labeling vertices by `Z13`, that local condition is the arithmetic-progression condition `x+y=2z`. However cross-block covered pairs make the actual condition weaker and explain why random permutations succeed much more often than the isolated-AP probability would suggest.

Independent random-permutation measurements on exact5/m11 rows: success probabilities are positive but small, typically about0.5–3% per random permutation; over1000 random permutations even tested harder rows had about7–15 successes. Thus the empirical 100/100 row coverage is plausible, but a simple independent-events or naive LLL proof is unlikely. A proof would need exploit strong overlap/geometry or use a finite algebraic/combinatorial enumeration argument.

This route is extremely attractive as a compressed certificate format even if no structural proof emerges: one permutation plus the induced color assignment/SDR witness is tiny and mechanically checkable.

### Enumeration/round-robin scope warning

The all-geometry enumerator and round-robin certificate route only cover the **reduced finite leaf** satisfying `55≤L.card` (equivalently cost≤23), `6≤k≤11`, support≥12. They do not by themselves cover raw `R2.H2`, which lacks the `55≤L.card` hypothesis. A simple outside-scope shape is one6-block plus five linear triples: cost24, pair completion size54, k6/support13. Therefore any certificate architecture must explicitly depend on the upstream reduction that introduces `55≤L.card`; do not cite these terminal witnesses as a standalone raw-root proof.

### Round-robin full exact5 scan milestone

R1 reports that deterministic library `rr10000-v1` covers all corrected exact5 canonical rows: **2,371,480/2,371,480**, independently validated. Maximum first-hit index is7807, so a fixed13-bit template index suffices. Fixed-width payload is estimated34–45 bits/row depending on `m`, about12.99MB bitpacked for exact5 terminals. The same library covers all300,477 allgeom reduced low-m depth6–8 rows and all but2 of28,679 χ≥6 terminals.

This eliminates terminal coloring/certificate semantics as the exact5 fallback bottleneck. It is not a structural proof or necessary normal form; remaining proof burden is canonical completeness and the reduced-leaf enumeration certificate, plus the upstream reductions that justify the finite leaf scope.

### Independent round-robin certificate spot audit

I independently reimplemented the binary certificate semantics in Python and audited1000 random exact5/m11 records from `rr_exact5_d11.bin`: all1000 valid. Checks included row linearity/support/cost, permutation validity, injective block colors, explicit uncovered-pair scan, vertex properness, and block-incidence avoidance.

One notation detail: the scanner uses `col(uv)=(p(u)+p(v)) mod13` rather than half-sum `(p(u)+p(v))/2`. These are the same round-robin factorization up to multiplication of color labels by2, so this is not a flaw.

### Platform scale barrier for certificates

Even the compressed round-robin terminal payload is far above the OMA single-file/PR scale: exact5 is estimated13MB and reduced-allgeom39MB before canonical completeness. Thus certificate bitpacking alone cannot close the prize target under the ~512KiB lint constraint. The viable architectures are either (a) proof-generating/procedural kernel verification of the enumeration with concise pruning invariants, possibly split across a carefully designed reduction tree, or (b) structural graph-theoretic proof that avoids full canonical enumeration. Terminal compression remains useful, but canonical completeness and platform scale are now the dominant bottlenecks.

### Finite PBD classification route for clique cores

A pairwise-intersecting family of6 linear blocks has a dual exact-cover structure: regard each original block as a point `0..5`; every original vertex of replication `r≥2` corresponds to a block of size `r` on these6 labels. Because every pair of original blocks intersects exactly once, these dual blocks cover every one of the15 pairs exactly once. Thus the intersection pattern is exactly a pairwise-balanced design (PBD) on6 points.

I enumerated these PBDs by exact cover: 353 labeled solutions but only **10 isomorphism types**. This is small enough for an independently kernel-checkable finite lemma. After adding replication-1/private vertices to satisfy original block sizes3–5, cost≤23, union≤13, most PBD types are impossible purely by arithmetic. The observed core taxonomy fits this framework:

- pure 6-star is the one dual block of size6 (type J), with two private vertices per row;
- the dominant Fano-minus-line family is the unique regular type I (`4` dual triples + `3` dual pairs, dual degree3 everywhere), with private vertices accounting for extended blocks;
- near-star core10/core14 are type E;
- rare exceptional cores3/4/11/12 fall in types F/H;
- types A–D/G have no feasible private-vertex completions under the arithmetic constraints.

This reduces the desired “15 core classification” from hypergraph canonical enumeration to a much smaller finite exact-cover lemma plus a finite private-vertex extension analysis. Remaining technical detail: private positions must be quotiented simultaneously by the automorphism group of each PBD type; raw replication-vector comparison is insufficient because row labels are arbitrary.

### Exact explanation of the fifteen 6-clique cores

The PBD/private-extension analysis matches the observed 15-core taxonomy exactly.

For each of the10 PBD6 types, let `b_i` be the number of non-private intersection vertices on original block `i`, and add `q_i` private replication-1 vertices. Final block size is `b_i+q_i`, cost is `Σ(C(b_i+q_i,2)-1)`, and union size is the number of PBD vertices plus `Σq_i`.

Arithmetic consequences:

- Types A–D/G: no feasible completions satisfying sizes3–5, cost≤23, union≤13.
- Type I (Fano-minus-line skeleton) has10 automorphism-orbits of private placements. Two have cost22 and union10; they cannot occur in the reduced leaf: with no additional block support≤10<12, while any additional block costs at least2 and pushes total cost above23. The other8 are exactly cores0,1,2,5,6,7,8,9.
- Type E has2 feasible placement orbits, exactly near-star cores10 and14.
- Type F has1, exactly core3.
- Type H has4 arithmetic placement orbits. The cost22/union10 orbit is impossible by the same support/cost argument; the other3 are exactly cores4,11,12.
- Type J has1, exactly pure star core13.

Thus `8+2+1+3+1=15`, precisely the reconstructed census. This is no longer just agreement with terminal rows: it is a small independent combinatorial derivation of why these are the only possible reduced-leaf 6-clique cores. The proof obligation is now the finite exact-cover enumeration of the10 PBD6 types plus the small private-placement orbit analysis, both suitable for kernel-checkable certificates or handwritten case analysis.

### Seven-clique PBD classification

The same method handles 7-cliques. Exact-cover enumeration of PBDs on7 row-labels, pruned by dual degree≤5 and at most13 non-private vertices, gives 5666 labeled solutions but only **11 isomorphism types**. Private-vertex arithmetic then eliminates almost all:

- types A–G/I/K have no feasible completion satisfying row sizes3–5, cost≤23, union≤13;
- type H has exactly one arithmetic completion, but it has cost23 and union9, so it cannot occur in the reduced leaf: with no additional block support≤9<12, while any additional block costs at least2 and exceeds total cost23;
- type J is the Fano plane. Its automorphism group has order168 and there are6 private-placement orbits satisfying the raw arithmetic bounds. The two cost23/union10 orbits are impossible by the same support/cost argument; the remaining four are exactly:
  - no private vertices, cost14/union7 = core0;
  - one private vertex on one line, cost17/union8 = core3;
  - two private vertices on one line, cost21/union9 = core2;
  - one private vertex on each of two lines, cost20/union9 = core1.

Thus the four observed 7-clique cores are also independently explained. The unified classification theorem is now just a finite PBD exact-cover lemma for n=6,7 plus elementary cost/support arithmetic.

### Per-core extension arithmetic and the star case

Cost sharply stratifies the anchor-core extension problem:

- cost21–22 cores admit at most one additional triple, or none;
- cost18–19 cores admit at most two triples (or one quadruple in a few cases);
- the only genuinely deep cases are the low-cost cores: Fano-minus-line core0 (cost12/union7), pure star core13 (cost12/union13), and one-private Fano core9 (cost15/union8). These also dominate the independent anchored census.

Thus reports that cost21 cores3/6/12 have tens of thousands of quotiented extension classes are inconsistent with cost arithmetic and indicate a numbering/counting artifact. Exact anchored isomorphism data instead has dominant core0/core9/core13.

The pure star core13 has a useful exact normal form. Write the six core triples as `{z,a_i,b_i}`, with disjoint outer pairs. No additional block can contain z: if it also contains any outer vertex in petal i, it meets the i-th core triple in two vertices. Hence every extension block is a transversal choosing at most one outer vertex from each petal. The uncovered pair graph before accounting for extensions is exactly the complete 6-partite graph on the six outer pairs, while z is isolated.

This suggests a non-enumerative construction. Arrange the six outer pairs as pairs of nonzero residues modulo13 whose pair-sums are distinct, e.g. `(1,2),(3,4),(5,6),(7,8),(9,10),(11,12)` with sums `3,7,11,2,6,10`. In the cyclic round-robin coloring, the covered intra-petal edge color is absent at both outer vertices, so the six core blocks can receive these six distinct colors. The center vertex imposes no further constraint because every edge incident to it is already covered. The unresolved part is the additional transversals: their internal covered edges create extra absent colors, but a fixed explicit pairing need not cover all transversals. This is now a narrow algebraic/combinatorial problem rather than general enumeration.

### Gallai decomposition route for order-9 critical exceptions

The two observed order9 critical-core graphs both have two universal vertices. This is probably not accidental. A classical Gallai decomposition theorem for color-critical graphs says that a `k`-critical graph on fewer than `2k-1` vertices is a nontrivial join of smaller critical graphs. Apply it twice:

1. a6-critical graph on9 vertices (9<11) decomposes as a join of smaller critical graphs;
2. if a5-critical factor on8 vertices occurs, it also decomposes (8<9).

Since the only2-critical graph is `K2`, 3-critical graphs are odd cycles (whose order is odd), and order/chromaticity budgets are tight, the expected shape is

`G = K2 join H`

where `H` is a4-critical graph on7 vertices. The two universal vertices observed in both order9 cores are exactly the `K2` factor. Thus classification of order9 exception cores reduces to the much smaller classification/realizability analysis of4-critical graphs on7 vertices, plus a proof that hypergraph incidence constraints realize only the two observed types.


Independent computational cross-check: exhaustive enumeration over the `2^21` simple graphs on7 vertices gives exactly **7 unlabeled vertex-critical 4-chromatic graphs**, with labeled counts `840,630,1260,2520,2520,1260,360` (total9390). This agrees with the published/computer-classification folklore that there are exactly seven4-critical graphs on7 vertices. Corrected canonical representatives are `FBn^?`, `FJa^O`, `FJa}o`, `FJemo`, `FJe~O`, `FJnVG`, `FLvn_`. The two hypergraph-realized residual types are exactly `FBn^?` and `FJa^O`, the two sparsest/lowest-triangle types. Thus the order9 exception problem is reduced further to excluding the five denser4-critical7 types under linear-hypergraph cost/support/incidence constraints.

This is a promising non-enumerative structural lemma. It also explains why order10/11 cores proliferate: the Gallai small-order join constraint becomes weaker as slack `2k-n` increases.
