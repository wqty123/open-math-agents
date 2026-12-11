# Independent structural analysis: high-pair lane as missing-color transversal (2026-12-11)

This note is semantic analysis, not yet a Lean artifact.

## Exact edge-coloring reformulation

Let `P` be the pair graph consisting of uncovered pairs. A proper edge-coloring of `P` with 13 colors extends the large-block coloring precisely when each large block `B` can receive a color missing at **every** vertex of `B` in the pair-edge coloring. Indeed a color used on an edge incident with a vertex of `B` is forbidden for `B`, while colors missing at all its vertices are safe.

At a vertex `x`, exact linear-space accounting gives

`pairDeg(x) + sum_{B large, x in B}(|B|-1) = 12`.

Thus, in any proper 13-edge-coloring of the pair graph, the number of missing colors at `x` is

`13 - pairDeg(x) = 1 + sum_{B large, x in B}(|B|-1)`.

So vertices incident with large blocks have several missing colors. The constructive task is not merely to edge-color the pair graph; it is to choose/control the missing-color system so that every large block has a common missing color, and intersecting large blocks receive distinct common missing colors.

## Cyclic round-robin algebra

Label vertices by positions in `Z_13` and color a pair edge `{x,y}` by `x+y`. For a fixed color `c`, the partner involution is

`tau_c(x) = c - x`.

At vertex `x`, color `c` is absent exactly when either `tau_c(x)=x` (the natural round-robin defect) or the pair `{x,tau_c(x)}` is covered inside some large block. Consequently, a large block `B` may use color `c` if, for every `x in B`, `tau_c(x)` is either `x` itself or shares a large block with `x`.

A clean sufficient special case is that `B` itself is invariant under `tau_c`. For a triple this means its positions have the form `{a,c-a,c/2}`. The actual witnesses are more general: the partner may lie in a different selected large block. This explains why simple affine/vertex-order symmetries are insufficient and why arbitrary-looking permutations occur.

For fixed `x`, as `c` ranges over all 13 colors, `tau_c(x)` ranges over all vertices exactly once. Hence the number of potentially forbidden colors at `x` is exactly `pairDeg(x)`: one for each pair neighbor. This is the precise Hall/SDR counting object.

## The `r=0,p=12` case is a one-point extension problem

In the refined local trichotomy, `r=0` implies `pairDeg(v)=12`, so `v` lies outside the large-block support. Since exact H4 support is at least 12 and there are only 13 vertices, support is exactly 12 and `v` is the unique outside vertex.

Deleting `v` therefore leaves a complete linear space on the 12 support vertices (large blocks plus pair edges). If that 12-point space has a proper 12-edge-coloring with a system of distinct missing colors at the 12 vertices, then assigning those missing colors to the twelve star edges `v-x` gives a 13-coloring of the full 13-point space. This is exactly a one-point extension / missing-color-SDR problem. Round-robin witnesses are one way to manufacture the transversal.

**Precision correction (following R1's audit):** here “proper 12-edge-coloring” must mean a proper coloring of **all residual blocks** in the 12-point linear space, large blocks and pair blocks alike. It is not enough to edge-color only the residual pair graph: assigning star-edge colors consumes missing colors at their endpoints and can invalidate a previously chosen large-block assignment. The r0 target is therefore residual full-linear-space coloring + injective missing-color transversal. This is distinct from the separate `LowcliqueMissingColor` glue, where a 13-color pair coloring is fixed first and large blocks are then assigned colors missing under that full pair coloring; the two formulations must not be mixed.

This explains why the lane resists small finite terminal enumeration even though the local large-block count is small: the hard object is the colorable extension pattern on a 12-point linear space, not the handful of large blocks alone.

## Relation to list-edge-coloring

A five-coloring of large blocks implies every pair edge has at least eight colors not forbidden by incident large blocks. However the numerical inequality in `pair_edge_five_color_slack_arithmetic` is not by itself the correct greedy line-graph slack condition. Greedy coloring would require, at edge `uv`, roughly

`13 - min(5,r_u+r_v) >= pairDeg(u)+pairDeg(v)-1`,

and this stronger inequality is not implied by the proved arithmetic. Any list-edge-coloring route therefore needs a stronger theorem exploiting the exact linear-space structure, not just the numerical inequality.

## Useful distinction

There are two different chromatic uses of five colors:

1. five-colorability of the large-block intersection graph (the master-split lane condition), and
2. existence of a five-coloring whose induced endpoint forbidden lists admit a pair-edge extension.

The first is necessary for the high-pair lane but not sufficient. The second is the actual constructive target.

## Lean interface audit: `LowcliqueMissingColor.lean`

R1's artifact sha256 `b48b1d6d182a4d250961f864f084358082ba49aee1f095dd0bd5a6eef9ec2939` independently compiled rc0 with clean three axioms.

Audit conclusion: the interface is semantically sound for families whose blocks all have size at least two. If a block is not large (`¬3≤card`) it is exactly a pair block, so the three-way case split covers large-large, pair-pair, and both mixed orientations. `missingColors` intentionally tracks only colors used by incident pair blocks; incident large-large conflicts are already controlled by the large assignment. This is not a hidden omission.

The remaining mathematical burden is exactly the construction of a proper pair-edge coloring together with a common-missing-color assignment for large blocks.

## Lean interface audit: `LowcliqueOnePointExtension.lean`

R1's artifact sha256 `0323ef4e02bdde05ed3dceed4d59ca3a1c36a0d752234beeb1a8fc11bf4d64f1` independently compiled rc0/clean. The support argument is correct: `largeRep=0` implies `v` is outside the large support, while support at least twelve inside a thirteen-point universe forces equality with the other twelve vertices.

Boundary caveat: this file proves only the support package. It does not yet construct or even define the residual complete linear space on those twelve points, nor the missing-color transversal. Those remain the constructive content of the r0 lane.

## Lean interface audit: full one-point extension constructor

Updated `LowcliqueOnePointExtension.lean` sha256 `f3a48f8a5c2eaadcd127bfd3c1e12f6ec36fc19bf869b32788980a8c7271a8ad` independently compiled rc0/clean. `exists_coloring_onePointExtension` is semantically sound: every block through `v` is assumed to be a star pair, so the mixed case is forced to meet the residual block at the non-`v` endpoint, where the missing-color hypothesis applies. Star-star injectivity and residual-residual properness cover the other cases.

The constructive gap is now exactly the existence of a residual full-linear-space coloring with an injective missing-color transversal. This artifact does not itself provide that coloring or transversal.

## Literature-derived structural alternative: Hindman split colorings

A relevant structural mechanism in Hindman-style EFL proofs is the *split coloring* one-point extension:

- if a reduced linear space on `w` points has a split coloring, then adding a new point joined only by pair edges preserves a split coloring;
- consequently, in the exact `r=0` high-pair branch, where the large support is exactly the other twelve vertices and every one of those vertices is incident with a large block, the problem can alternatively be reduced to existence of a split coloring of the residual reduced 12-point linear space.

This is not the same as the missing-color-transversal formulation. It may be more promising because the pair-only point is handled by a uniform color-shifting construction rather than by solving an SDR afterward. The hard computational/contentious part is still existence of split colorings for the relevant reduced 12-point spaces. However exact-H4 cost `≤23`, at most eleven large blocks, block sizes at most five, and peeled-core conditions are far more restrictive than the class of all reduced 12-point linear spaces. A targeted proof or enumeration of split colorings under those constraints may be feasible where the unrestricted census is not.

This observation is informed by the public Hindman/EFL literature; no external proof or certificate is being copied into the formal artifact chain.

## Independent audit of support-12 refinement

`exists_r0_highPair_vertex_of_largeSupport_card12` has been independently compiled from sha256
`cca73578a001c71871f584daaeba12ec6704c409935ac89e2341e4c9fca57722`; it is rc0 with axioms
`propext`, `Classical.choice`, and `Quot.sound`.

The theorem is mathematically sound: a twelve-point large support in the thirteen-point universe
has exactly one outside vertex `v`; since no large block contains `v`, the exact partner identity
forces `pairDeg L v = 12`. Hence support-12 instances are automatically in the r0/one-point lane.
The docstring's word "unique" is justified by cardinality of the complement, although the formal
theorem returns only the existential package and does not separately state a uniqueness proposition.

This sharpens the case split:

- support exactly 12: Hindman/split-coloring or one-point-extension lane;
- support 13: no r0 vertex can occur, so any high-pair witness is necessarily in the r1/r2 local lanes.

Unrestricted enumeration experiment context: generating all linear large-block systems on twelve
vertices with sizes 3–5 and cost at most 23, without criticality/colorability pruning, already has
exact-isomorphism layer sizes 3, 12, 56, 223, 1034, 4823, 22745, 88232, 156964 through depths 1–9.
This is far smaller than the unrestricted 12-point linear-space census, but still large enough that
split-coloring certification needs cost/support/peeled-aware pruning or reuse rather than naive
per-row witnesses.

## Cyclic backbone formalization

`CyclicPairColoringBackbone.lean` independently formalizes the arithmetic common to cyclic
round-robin and Hindman split colorings:

- twelve-point pair color `x+y+1 mod 12` is proper at each vertex and satisfies the split
  alternative on every ordered pair;
- thirteen-point pair color `x+y mod 13` is proper at each vertex;
- the missing loop colors `x+x mod 13` are injective in `x`, and each is absent from every pair
  edge incident with `x`.

The file compiles rc0 with axioms `propext` and `Quot.sound`, sha256
`2f18c3c29cad52bd7c3f96c7055fa391bbb0e6ab77a596fe0bcc91c921ff6b61`. This is only the pair-edge
backbone; it does not yet assign colors to large blocks or prove the required recoloring/transversal
step.

## Exact cyclic-safety glue

`LowcliqueCyclicRoundRobinGlue.lean` now formalizes the precise fixed-backbone reduction.  A large
block `B` is safe for cyclic color `c` when every `x∈B` has its cyclic partner `c-x` either equal
to `x` or inside `B`.  The file proves that if:

- residual pair blocks are colored by the cyclic rule,
- every large block receives a safe cyclic color,
- intersecting large blocks receive distinct colors, and
- no residual pair has both endpoints inside a large block,

then the union of large and pair blocks is properly colored.  This is exact glue only; it does not
show that safe colors exist.  In particular the correction stands: fixed cyclic backbone plus this
glue does not by itself solve large-block assignment or recoloring.

The artifact compiles rc0 with axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Hindman arithmetic-core audit

`HindmanSplitColoring.lean` sha256
`398a08f70c8d5cf8712dd7d2160f71028219de7720b7b348b469c7964eda225c` independently compiles rc0 with
axioms `propext`, `Classical.choice`, and `Quot.sound`.

Audit verdict: the pointwise `Low/High` encoding is semantically faithful for nonempty lines and
avoids min/max API without changing the mathematics.  `shiftColor` correctly implements Hindman's
shift: low lines keep their color, high color-zero lines move to the new top color, and other high
lines drop by one.  The three proved lemmas cover shifted splitness, old-old properness, and
old-new-pair exclusion.  This is only the arithmetic core; the remaining family-level theorem must
still construct the extended family, define colors of new star pairs, and close star-star cases.

## Full Hindman one-point-extension audit

The updated `HindmanSplitColoring.lean` sha256
`a65d9ff49b3a090bda132872299c7181f74493aede60268c6a7d4659dcc1080a` independently compiles rc0 with
axioms `propext`, `Classical.choice`, and `Quot.sound`.

Audit verdict: `exists_hindman_onePointExtension` is semantically sound.  Its input family is the
full extended family; blocks through `n+1` are required to be star pairs, while residual blocks are
those avoiding `n+1`.  The proof correctly separates star-star, star-residual, and residual-residual
intersections.  Star pairs are split because every point of `{x,n+1}` is strictly above `x-1` when
`1≤x≤n`.  Residual lines preserve splitness by the arithmetic shift lemma.

Important boundary: this theorem does **not** produce the initial split coloring of the residual
reduced space.  Thus the Hindman route's entire remaining trusted gap is now exactly existence or
certification of split colorings for the relevant residual 12-point spaces.  No large-block coloring,
recoloring, or missing-color transversal is needed after such an initial split coloring is supplied.

## Retracted minimal-subcover monotonicity

A proposed reduction to inclusion-minimal spanning large-block subcovers is unsound and is recorded
here only as a warning.  If `H0 ⊆ H`, it is false that `completion(H) ⊆ completion(H0)`: extra large
blocks of `H` are not lines of `completion(H0)`; only their internal pair edges appear there.  Thus a
split/proper coloring of `completion(H0)` does not restrict to colors for the extra large blocks.
Any salvage would require a genuine merge/recolor lemma, not monotonicity.

## Proposed targeted split-certificate format

A kernel-checkable support-12 certificate can be compact even if the targeted census is large.  For
each canonical large-block family on twelve residual points it suffices to store:

1. the large-block masks and the vertex permutation giving the split labeling;
2. one 4-bit color for every completion line (large blocks plus residual pair lines), in a fixed
   deterministic line order.

Since cost `≤23` implies at least 43 completion lines but typically not many more, the coloring
payload is only a few hundred bits per row.  Properness does not require quadratic pair checks in
the trusted mathematical specification: it means exactly that each color class is a matching.
Operationally a checker can verify disjointness by accumulating vertex masks per color.  Splitness
is pointwise: for every line `A` and color `c`, either every labelled endpoint is `>c` or every
labelled endpoint is `≤c`.

The completeness side still needs a certified enumeration of the relevant exact-H4 support-12 large
families up to vertex relabeling, plus raw→canonical isomorphism witnesses as in the 355-row lane.
Thus this format does not solve completeness, but it avoids the memory blowup of explicit pairwise
`certB` certificates and fits the already audited Hindman extension theorem exactly.

## Automatic star-pair structure in r0

`exists_star_pair_of_largeRep_zero` has been added to `LowcliqueOnePointExtension.lean`: under the
minimum block-size hypothesis, every block through an r0 vertex is automatically a pair.  Thus the
star-pair hypothesis required by both the missing-color constructor and the Hindman one-point
extension is not an extra mathematical assumption in the support-12 lane; it follows directly from
`largeRep=0`.  Updated sha256 `1c6a24a8b7011f5b75595937c665e0f51c333fb243f4f9e69923b2bd48a92fc0`,
rc0, axioms `propext`, `Classical.choice`, `Quot.sound`.

## Experimental split-CSP certificates for lowclique support12 rows

A targeted CSP experiment now gives split colorings for **all 215 support12 rows** in the 355-row
lowclique round-robin catalog.  Files:

- `independent_audits/split_csp_lowclique215.py`
- `independent_audits/lowclique215_split_certificate_experiment.jsonl`

Method: relabel each terminal row by its stored round-robin permutation, delete the missing support
vertex, use a cyclic rotation of the remaining twelve vertices as the Hindman order, and solve the
proper-coloring CSP whose color domains are exactly the pointwise split alternatives
`c < min(A)` or `max(A) ≤ c` in palette `0..11`.  Pair colors are not fixed to the cyclic backbone;
they are CSP variables.  All 215 rows solve quickly.  In the identity rotation, 176/215 solve; the
remaining 39 solve after rotations 1, 2, 3, or 5.  No reflection was needed.

Interpretation: the modulo-13 round-robin pair backbone is intrinsically split after deleting one
vertex: every uncovered pair line is split in every row.  The obstruction to using fixed backbone
colors is large-block assignment plus color-12 pairs, confirming that pair-color adjustment is
necessary.  These JSONL rows are **experimental certificates**, not yet Lean kernel certificates;
they do not close the Hindman endpoint.  In particular, they cover only lowclique catalog rows, not
all reduced support12 spaces or highclique support12 states.

## Formal modulo-13 split backbone

`HindmanRoundRobin13SplitBackbone.lean` now formally proves the key arithmetic fact observed in the
CSP experiments: for any `x,y ∈ {1,…,12}`, the modulo-13 round-robin pair color `(x+y)%13` is
pointwise split in Hindman's sense.  If `x+y<13`, the color is above both endpoints (a Low line); if
`x+y≥13`, the wrapped color is below both endpoints (a High line).  The file compiles rc0 with
axioms `propext`, `Classical.choice`, `Quot.sound`, sha256
`102204138b656fa8e338a1ae1efa59530debfe38e17f24ae452958d8f525ac5a`.

## Highclique support12 terminal rows and STS high-pair random tests

The split-CSP experiment extends far beyond the 215 lowclique rows:

1. Parsing the compressed `TermC*T12` data in the packaged highclique proofcert, all **9319/9319**
   exact support12 terminal rows have a split coloring for at least one cyclic rotation.  See
   `split_csp_highclique9319.py` and `split_csp_highclique9319_summary.txt`.
2. In 1000 random subsets of the 20 cyclic STS(13) triples avoiding vertex 0 — precisely a large
   five-colorable high-pair family not represented by terminal-row catalogs — **1000/1000** had a
   split coloring after some cyclic rotation.  Counts were uniform across sizes6–11; see
   `split_csp_sts_random1000_summary.txt`.

This is strong evidence that Hindman support12 colorings are broadly available, including in the
hard five-colorable high-pair lane.  It is still not a trusted-chain closure: the solver is not
kernelized, the certificates are not yet Lean-checked, and random STS success is not a completeness
theorem for residual reduced12 spaces.

## R1 support13 enlarged-Hindman and case-split audit inputs

Independent compile checks here:

- `HindmanEnlargedLineExtension.lean`: sha256
  `bcdeb08daa6a6be568aa65bc1725c602f678784881ea49388925d55a9b9850f2`, rc0, axioms three.
  Semantic audit: the enlarged-line theorem is sound as an interface.  Important boundary: it proves
  only properness, not split preservation; `A0` must not itself be present in the extended family;
  new-point blocks other than the enlarged line must be star pairs avoiding `A0`; and the explicit
  side condition is `shiftColor n A0 (f A0)=n`.  Positive one-based color0 is sufficient but not the
  stated general hypothesis.
- `LowcliqueSupport13HighPairCases.lean`: sha256
  `b955d0dbe7918654c6d86566076a672731b8e72196cfbe543a2482d66790de86`, rc0, axioms three.
  Semantic audit: support13 indeed excludes r0 because every vertex is in the large support; the
  trichotomy therefore leaves r1/r2.  Unique r1 block extraction is correct.  No hidden support12 or
  colorability assumption is introduced.

R1's experimental results are consistent with our independent support12 experiments: r1 forced
color0 split CSP solved 1165/1165 sampled rows, while exact-five r2 pair-edge MRV solved
35,214/35,214 scanned canonical rows.  These remain computational evidence, not kernel/completeness
certificates.

## Audit of R1 exact-five r2 solver

File reviewed: R1 `scan_r2_exact5_flexible.cpp`, with log counts d8 35/0, d9 1145/5,
d10 121073/6254, d11 231606/28955, total r2-only scan 353859, exact-five 35214, solved 35214,
first-coloring-solved 35214.

Semantic audit of the constructive test:

- exact-five filtering is correct: accept only rows 5-colorable and not 4-colorable.
- r2-only filtering is correct for canonical large-block systems: `rep` counts incident large
  blocks, rows with any r1 high-pair vertex are skipped, and rows require at least one r2 vertex.
- large-block coloring validity is ordinary proper intersection coloring.
- pair-edge coloring is the correct missing-edge model: an uncovered pair receives a color absent
  from all incident large blocks at either endpoint; pair-pair compatibility is enforced by distinct
  colors at their common endpoint.  Thus a successful result is enough data, in principle, for a full
  constructive coloring.
- the reported `firstsolved=35214` means the first enumerated five-coloring of the large-block graph
  already admits a pair-edge coloring in every exact-five scanned row.

Important limitations:

1. The program emits only booleans/counts, not the actual large-block color vector or pair-edge
   assignment, so there is currently no certificate to kernel-check.
2. Backtracking has a 100000-node cap.  Because all exact-five rows solved, this does not affect the
   positive rows, but future certificate generation should expose node counts rather than treat cap
   exhaustion as UNSAT.
3. The scan assumes the input `allrows_K5_d*.txt` files are exactly the canonical support13 rows and
   completeness-pruned census; that completeness assumption is external to this experiment.
4. This is evidence for a low-friction certificate generator, not yet a trusted finite theorem.

Conclusion: the constructive logic is sound; the next blocker is certificate emission and a verified
checker, not more search power.

## Exact-five pair-certificate semantic glue

`ExactFivePairCertificateGlue.lean` is now available and compiles rc0 with axioms
`propext`, `Classical.choice`, `Quot.sound`.  It defines `ExactFivePairCertificate L` as:

- a proper `Fin 5` coloring of large blocks;
- a proper `Fin 13` coloring of pair blocks;
- endpoint-wise mixed avoidance: every pair-block color differs from the embedded color of every
  incident large block.

`proper_certificateColor` proves these data combine into a proper coloring of the whole family, and
`exists_subtype_certificateColor` gives the exact subtype-valued conclusion used by
`HighPairColorableSupport13Endpoint`.  Thus generated exact-five certificates can plug directly into
the trusted chain once they carry kernel-checkable proofs of the three certificate fields.

## Support13 r1/r2 architecture now Lean-packaged

`HighPairSupport13CaseArchitecture.lean` compiles rc0 with axioms `propext`, `Classical.choice`,
`Quot.sound`.  It defines separate endpoints for:

- r1: enlarged-Hindman constructive lane;
- r2: exact-five certificate lane returning an `ExactFivePairCertificate L`.

The theorem `highPairColorableSupport13Endpoint_of_r1Hindman_of_r2ExactFiveCertificate` combines them
into the sharpened `HighPairColorableSupport13Endpoint`.  This is semantic architecture only: neither
endpoint is yet closed by certificates.

## R1 split-certificate computational checker audit

`SplitCertificateCompute.lean` independently compiles rc0.  Audit of the checker logic:

- `fits` correctly tests that a pair mask is not contained in any large block, because clearing one
  bit of a two-bit intersection is zero exactly when the intersection has at most one point.
- deterministic completion order is large blocks first, then pair masks with `j` outer and `i` inner.
- one-based pointwise splitness is correctly encoded as `max≤color ∨ color<min`.
- the quadratic properness test correctly enforces different colors on distinct intersecting lines.
- large masks are checked in-range, nodup, size3–5, and pairwise linear.

Important boundary: the checker validates a completion coloring in isolation.  It does not yet prove
that the supplied large masks are exactly the large-block family/residual family of a target row, nor
support/cost/canonical-row membership.  Those identities must be part of the semantic soundness or
row-instantiation layer.  R1 explicitly has not yet added the soundness theorem, so this is a validated
payload format, not yet a trusted certificate theorem.

Update: `HighPairSupport13CaseArchitecture.lean` now also instantiates the sharpened integration's
`HighPairColorableSupport13ColorableEndpoint` from the same r1/r2 endpoints.  Both the original and
sharpened endpoint versions compile rc0 with the three standard axioms.

Update on R1's 215-row checker payload: `TestSplitCert215.lean` sha256
`c270182a7d72fc15483ee40843332fca05b5b219edb339322d1ccff7eef8b748` independently compiles here and
its `#eval` returns `true`.  This validates the payload format computationally.  It still does not
link the relabeled masks back to the original lowclique rows; the permutation/order data and a
soundness theorem are required before trusted use.  The attached converter script appears stale or
truncated for reproduction because its final loop emits only the first five evals, while the test
file itself correctly contains 215 entries.

## Row-linked split certificates and soundness audit

Updated artifacts independently compiled here:

- `SplitCertificateCompute.lean` sha256
  `bc948bf3818a0a1392e1728ffad9ffa72a9186db2121a0f8a362c94f39cfd8b8`, rc0.
- `SplitCertificateSoundness.lean` sha256
  `98bc2ecda4584d2b63eafa3c282a34b7f15d673f1de1485e7c1dd31f35c7e664`, rc0, axioms three.
- `TestSplitRowCert215.lean` sha256
  `a73f0dc0336372f961a2917abdbdaf686b22314f80806b13541d1cdaa421c2c2`, `#eval` true.

Audit conclusions:

1. The lambda-binding bug fix is semantically correct.  The checker now also validates `lines.Nodup`
   and in-range completion masks, closing the duplicate/out-of-range escapes present in the first draft.
2. `exists_splitColoring_of_splitCertificateOK` is a genuine semantic soundness theorem for the
   certificate completion family: it yields palette-bound, pointwise split, proper coloring.  The
   proof's decode/encode use is legitimate because all completion masks are checker-bounded.
3. `rowIdentityOK` is the right computational linkage shape: exact support mask equality plus exact
   ordered relabeling of target large blocks.  This rules out the earlier unlinked-permutation problem.
4. `emit_rowcert215.py` is now a plausible exact reproducer for the 215-row test artifact, although it
   still depends on a local `/home/ubuntu/convert_splitcert_test.py` helper rather than being fully
   self-contained.

Remaining trusted gap is exactly the semantic transport layer: interpret the Fin12 completion-family
coloring back on the Fin13 support-twelve residual large/pair family using the stored order, then apply
Hindman one-point extension.  Lowclique 215 rows are only the lowclique support12 subset, not all rows
needed by `HindmanSupport12Endpoint`.

## Exact-five computational certificate checker

`ExactFivePairCertificateCompute.lean` now compiles rc0.  It checks the exact payload shape needed by
the exact-five r2 lane:

- large masks valid size3–5, nodup, pairwise linear;
- one `Fin5` color per large block, proper on intersecting large blocks;
- deterministic uncovered pair lines, one `Fin13` color each, proper on intersecting pairs;
- mixed large/pair intersection colors differ, using the numeric embedding of the five palette.

This matches the sound constructive logic audited in R1's solver.  The remaining trusted step is a
semantic soundness theorem transporting this computational checker into `ExactFivePairCertificateGlue`,
plus row identity/completeness for the input large-block list.

## Full exact-five r2 payload audit

R1's `r2_exact5_certificates.txt` contains 35,214 rows.  Independent Python revalidation here checked
all rows against the deterministic `pairMasks 13` order: large-block shape/linearity, lengths,
palettes, large properness, pair properness, and mixed endpoint avoidance.  Result: **35,214/35,214
valid, 0 bad**.  R1's `ExactFiveCertificateCompute.lean` sha256
`2c3ed816d87df6ecf0046e87f8c9e8eabd395b5ba1b4fcbedd8c09caf711cc36` independently compiles rc0 and is
semantically the parameterized version of the same checker as `ExactFivePairCertificateCompute.lean`.

Boundary: these payloads are valid certificate data, but not yet trusted proofs.  Missing pieces are
semantic soundness into `ExactFivePairCertificateGlue`, row identity/completeness, and a compact
kernel representation.  Exact-fiveness itself need not be certified for the sharpened endpoint; a
proper five-coloring is sufficient, while the external row-classification determines which rows are in
the r2 exact-five lane.

## Exact-five semantic soundness first interface

`ExactFiveCertificateSoundness.lean` now compiles rc0 with axioms `propext`, `Classical.choice`,
`Quot.sound`.  Its `certificateOfPayload` constructs an `ExactFivePairCertificate` for the payload's
large/pair completion family from:

- proper large/pair color lists in deterministic order;
- mixed intersection avoidance;
- finite bit-count and in-range side facts.

The side facts are exactly the kind of per-row propositions generated certificates can discharge by
kernel `decide`; the nontrivial semantic transport (large/pair source classification, lookup colors,
properness, mixed avoidance) is now proved once.  Remaining integration work is to package those side
facts into the checker/packed format and prove row identity between payload families and target exact
H4 families.

## Positive-natural split transport audit

`SplitCertificateNatTransport.lean` sha256
`30da03c93b43b6d62bee846bb5942b759d54981043b0462ff8897c0c6ce46752` independently compiles rc0
with the three standard axioms.  Semantic audit passes: the `Fin12` position `i` is embedded as
positive natural `i+1`; Low/High orientation is preserved correctly; properness is pulled back along
the injective embedding.  This is a valid initial-coloring coordinate transform for Hindman.
It does not yet construct the extended family or prove row identity with a target Fin13 family.

R1 reports 9319/9319 highclique support12 row-linked certificates emitted and validated; the packed
payload is archived compressed here for reproduction, but independent revalidation of row linkage was
not repeated in this audit because the row-linked JSONL itself was not attached.

Update: exact-five soundness is now packaged as a single computational checker.
`ExactFiveCertSoundness.exactFiveKernelCertificateOK` conjoins R1's payload checker with finite
bit-count/bound checks, and `certificateOfKernelPayload` proves `Nonempty` of the semantic
`ExactFivePairCertificate` directly from `checker=true`.  The first emitted full payload row evaluates
`true` in Lean.  This removes the need for ad hoc manually separated side hypotheses; generated row
certificates now only need kernel-check the combined Boolean plus row identity/completeness.

## Hindman support12 certificate glue audit

`HindmanSupport12CertificateGlue.lean` sha256
`c644b52dd5bcecb06020fbde4a800a318e3c08a6c8247248840bc829387a1975` independently compiles rc0
with the three standard axioms.  Semantic audit passes: point `13` is exactly Hindman's `n+1` for
`n=12`; residual blocks are precisely those avoiding `13`; star-pair colors `x-1` match the Hindman
construction; the output is a full proper and split coloring on the natural-position family.

This closes the abstract chain `splitCertificateOK → NatTransport → Hindman one-point extension`.
It does not by itself close `HindmanSupport12Endpoint`: remaining work is the geometric/semantic
transport from a Fin13 exact-H4 support12 family, through the stored row order, to this natural-position
family and the exact residual equality `L.filter(13∉A)=natCompletionFamily blocks`.


Additional endpoint bridge: `exists_certificateOfKernelPayload` now converts the combined checker
soundness theorem into the exact `∃ cert : ExactFivePairCertificate ..., True` shape required by the
r2 case architecture.  It also compiles rc0 with the three standard axioms.


Family-level integration: `exists_subtype_coloring_of_kernelPayload_of_family_eq` now proves the
endpoint's subtype proper-coloring conclusion whenever the target family is propositionally equal to
`exactFiveFamily 13 blocks`.  Thus exact-five r2 row integration is reduced to kernel-checking the
combined Boolean certificate plus proving this family equality/row completeness.

## Independent regeneration/validation of highclique 9319 split row certificates

The emitter was rerun locally from `/tmp/hcproof`; it reproduced exactly sha256
`bccdf05427f6edeee203a65928046367e5e9ecdbefe1df247509b67acbc59328` with 9319 rows.  Independent
validation of every row checked: order shape, exact support mask, exact ordered relabeling, certificate
block shape/linearity/nodup, deterministic completion length, palette, pointwise splitness, and
properness.  Result: **9319/9319 valid, 0 bad**.  Rotation distribution: 0:7458, 1:1465, 2:231,
3:75, 4:70, 5:12, 6:3, 7:5.

This is strong validated certificate data.  It still requires semantic rowIdentity transport and a
completeness connection from the highclique terminal enumeration to the exact-H4 support12 lane.

## Packed-permutation row identity audit

The updated `SplitCertificateCompute.lean` independently compiles rc0.  Audit of
`rowPackedPermIdentityOK`: the five-bit packed permutation is a full target-vertex→certificate-position
map; position12 is reserved for the deleted vertex; support equality and ordered target-block relabeling
are the correct semantic linkage shape.  The nested-looking `packedPermOK` lambda is semantically the
intended pairwise injectivity check, though it should eventually be parenthesized more explicitly for
readability.

Independent Python validation of all 9319 packed-permutation rows checked permutation validity,
missing-point support equality, exact relabeling, certificate linearity/shape, unpacked color palette,
splitness, and properness: **9319/9319 valid, 0 bad**.

R1's kernel-performance warning is important: `by decide` on nested tuple/list chunks is currently too
expensive.  These payloads should be treated as validated certificate data until a bitstream/nat-indexed
kernel checker or per-row reflection architecture is chosen.

## Fin13 image transport and palette strengthening

`HindmanSplitColoring.exists_hindman_onePointExtension` has been strengthened to expose the full
extended palette bound `c A < n+1`; the construction already had this bound but did not state it.
`HindmanSupport12CertificateGlue` now propagates `c A < 13`.  Both compile rc0 with the three
standard axioms.

New `HindmanFin13ImageTransport.lean` compiles rc0/three axioms.  Its main theorem
`exists_fin13SubtypeColoring_of_natImageCertificate` pulls a certificate-generated natural-coordinate
Hindman coloring back along any injective embedding of `Fin 13` into naturals, producing exactly the
subtype proper coloring required by the finite endpoint.  The remaining transport obligations are now
only the concrete permutation/residual-equality/star-pair hypotheses on the embedded image family.

## Concrete missing-vertex/star-pair transport

`HindmanStarPairTransport.lean` sha256
`b65a24868e3994f693ff8e8a63468c253d8ca49e41c2d6d02637f49b8721bca0` compiles rc0 with the three
standard axioms.  It constructs the positive-natural embedding from a `Fin 13` permutation, proves
that a vertex absent from every large block produces exactly Hindman star pairs, defines canonical
star colors, and packages everything in
`exists_fin13SubtypeColoring_of_certificate_of_missing_large_vertex`.

Consequently the only remaining row-transport hypothesis is the residual completion-family equality
`hres`: after permutation, the blocks avoiding the missing vertex must equal the certificate's
positive-position completion family.  This is exactly where packed-permutation rowIdentity and the
linear-space pair-completion argument must connect.

## Geometric punctured-completion theorem

`LinearSpacePuncturedCompletion.lean` compiles rc0/three axioms.  Its theorem
`residual_eq_completionIn_erase` proves the key geometric equality: after deleting a vertex absent
from every large block, the residual lines of a linear space are exactly the large blocks plus all
uncovered pairs inside the punctured vertex set.  This is independent of masks and certificates, and
is the linear-space pair-completion ingredient needed for the final `hres` transport equality.

## Residual-image packaging

`HindmanResidualImageTransport.lean` compiles rc0/three axioms.  It proves the missing-vertex filter
commutes with the injective positive-natural image and packages the full one-row theorem
`exists_fin13SubtypeColoring_of_certificate_of_embedded_completion`.  The only remaining row-specific
input is equality of the embedded punctured completion with `natCompletionFamily blocks`.

## Completion map commutation audit

R1's `CompletionMapCommute.lean` sha256
`657e54a1cea7689b4d8d262e185e3c15f8f99129a9b82417af03bebc2d6dbcef` independently compiles rc0 with
the three standard axioms.  The proof direction and subset/cardinality transport are correct.  Important
interface constraint: it currently requires both vertex types to be `Fintype`, so it cannot be applied
directly with codomain `ℕ`.  The correct use is the finite intermediate certificate type `Fin 12`;
positively embedded natural coordinates should be introduced only after the finite completion equality.

## Full hres geometric/completion chain audit

Updated `PackedPermPuncturedEquiv.lean` sha256
`85621ee1a0e8c4c7a7381d2d1783b6337f508c1eab7b23ca544fa8766c575012` independently compiles rc0 with
the three standard axioms.  Audit confirms the chain is directionally correct: punctured subtype
inclusion, finite `Fin12` equivalence, positive embedding, geometric punctured completion, completion
map commutation, and finite certificate representation are composed without using `completionIn` over
`ℕ`.  The final theorem `exists_fin13SubtypeColoring_of_certificate_of_largeImage` genuinely yields
the endpoint-shaped subtype proper coloring once the row-level large-image identity is supplied.

The geometric/pair-completion portion is therefore closed.  The only concrete row-transport gap is
semantic extraction of packed permutations and the mask/decode large-row identity from packedperm
certificate data, plus row completeness.

## Packed-permutation semantic extraction completed

`PackedPermSemantics.lean` independently compiles rc0 with only the three standard axioms.  It now proves:
semantic extraction of `packedPermOK` into a vertex equivalence, missing-vertex characterization, decode/relabel
alignment, support-mask missing-vertex avoidance, conversion of packed row identity into the exact large-image
identity required by `PackedPermPuncturedEquiv`, and the endpoint-shaped theorem
`exists_fin13SubtypeColoring_of_packedRowCertificate`.

Thus the Hindman support12 chain is closed modulo one precise row-completeness input: `targetBlocks` must be a
mask representation of `L`'s large blocks.  No semantic gap remains in the packed certificate transport itself.

## Highpair endpoint large-count strengthening

The sharpened highpair endpoint now carries `6 ≤ largeBlocks.card ≤ 11`, both immediate fields of
`ExactH4Input`.  This is not a semantic weakening of the master theorem: the endpoint is only instantiated
inside exact-H4 input where those bounds are already assumed.  It removes the apparent need to enumerate
support13 rows with large-count outside the d6--d11 range.  Updated sharpened integration, highpair case
architecture, and highclique12 integration all compile rc0 with the three standard axioms.

## Exact-five row representation transport completed

`ExactFiveCompletionRepresentation.lean` compiles rc0 with only the three standard axioms.  It proves that
every complete linear family is exactly its large blocks plus uncovered pair lines, and packages this as
`exists_subtype_coloring_of_packedExactFiveRowCertificate`: packed exact-five kernel row certificate plus
`blocks.toFinset.image(decode13)=largeBlocks L` directly yields the endpoint subtype coloring.  Thus support13
semantic transport is closed modulo row completeness/census, matching the Hindman support12 situation.

## Constructive row interfaces isolated

`ConstructiveRowEndpointInterfaces.lean` compiles rc0 with only the three standard axioms.  It defines the
two exact remaining census propositions:

- `HindmanSupport12PackedRowCompleteness`: every exact-H4 support12 family has a packedperm row certificate
  whose target masks exactly represent its large blocks; this implies `HindmanSupport12Endpoint`.
- `HighPairSupport13ExactFiveRowCompleteness`: every sharpened support13 highpair instance has a packed
  exact-five row certificate whose masks exactly represent its large blocks; this implies the sharpened
  highpair endpoint.

Thus no semantic transport obligations remain in either constructive lane.  The only mathematical/computational
residue is proving these two row-completeness propositions with kernel-feasible census regeneration or
compression.

## Packed sample audit

Both supplied sample100 files were independently checked twice:

- independent Python reimplementation of the Lean bit/checker semantics: split12 100/100 valid, exact-five
  100/100 valid;
- direct Lean `#eval`: all 100 split rows pass `splitPackedPermRowCertificateOK`; all 100 exact-five rows pass
  both `exactFivePackedCertificateOK` and `exactFivePackedKernelCertificateOK`.

No format/order/packing mismatch was found in the samples.  This validates the interfaces but not census
completeness or full-payload kernel feasibility.

## Support12 rotation-greedy scanner semantic audit

Independent audit of `scan_split12_nosix.cpp` and `convert_split12_packedperm.py` found no coordinate or
split-domain inversion:

- missing vertex and residual cyclic rotation use the same formula in scanner and converter:
  `y=(x-miss+13)%13`, `pos=(y-1+rot)%12`, while `miss` maps to packedperm position 12;
- for a line with bit-coordinate minimum `mn` and maximum `mx`, Lean `splitMask` permits exactly colors
  `0..mn` or `mx+1..11`; the scanner domain uses exactly those intervals;
- completion pair order is the Lean order (`j` outer, `i` inner);
- certBlocks are generated by the same packed permutation subsequently encoded in `w`.

The CSP tie-breaking heuristic is not itself mathematically significant.  In particular, even if its
64-bit degree tie-break is implemented imperfectly in C++, that affects only which rotation is first
successful, not correctness: the generated coloring is independently validated by the kernel checker.

Important compression consequence: a reflective kernel does **not** need a separate soundness theorem for
the backtracking/greedy solver.  It can recompute colors and then run the already-sound
`splitCertificateOK`; wrong solver output simply makes the checker false.  Thus solver reflection is a
computational engineering problem, not an additional mathematical trusted base.  Likewise `certBlocks` is
redundant in the packedperm format because row identity requires it to equal the relabeled target blocks;
the minimal row witness is target row regeneration plus missing/rotation data, with colors recomputed.

The main residual caveat is kernel feasibility, not semantics: the precise MRV solver must be reproduced
bit-for-bit if rotation-only certificates are used, because a rotation that is greedy for one deterministic
solver need not be greedy for another.

## Split12 Lean reflective greedy prototype

`SplitReflectiveSolverCompute.lean` compiles rc0.  It implements a deterministic no-backtracking MRV solver,
recomputes certificate blocks from packedperm rows, and validates reconstructed colors with the ordinary
`splitCertificateOK`; therefore no solver-soundness theorem is required.  On the supplied sample100 it produced
valid kernel-checkable colorings for 90/100 rows.  Ten failures are hard rows for this greedy solver, not bad
colorings.

Important qualification: this Lean solver is **not yet certified bit-for-bit identical** to the external C++
scanner.  That is not a soundness problem, but rotation streams must ultimately be generated or rechecked
against the exact Lean solver that will be kernelized.  The prototype nevertheless demonstrates the compressed
certificate shape and exposes the correct reflection boundary.

## Reflective prototype independent audit

R1's `ExactFiveGreedyReflective.lean` and `Split12GreedyReflective.lean` both independently compile rc0.
Their solver correctness model is soundly staged: reconstructed colors are untrusted and are accepted only
after the existing certificate checker validates them.

Independent sample100 results:

- split12 R1 prototype: 90/100 reconstructed colorings pass the full packedperm row checker; 21/100 match
  the original packed colors exactly.  The 69 valid-but-different rows are not a semantic problem because the
  compressed format must define rotations relative to one fixed deterministic solver, but bit-for-bit C++
  equivalence is not established by these samples.
- exactFive R1 prototype at rotation0: 100/100 reconstructed pair-color payloads pass
  `exactFivePackedCertificateOK`; only 3/100 match the original packed pairs exactly.  Again, validity is more
  important than equality, but scanner-equivalence claims must be tested against the new rotation stream, not
  old backtracking payload colors.
- new `ExactFiveLargeGreedyReflective.lean`: 100/100 sample rows reconstruct the original packed large colors
  exactly.  Combined with R1's full-census statistic that 99.10% of rows are large-greedy, this closes the
  large-color compression interface at prototype level.

Engineering caution: these are List-based semantic prototypes.  The measured 11.73s/1.63GB per support12 row
means they are specifications, not kernel-production implementations.  Production must use packed-Nat
bitstream/nat-indexed tables and chunked validation.

## Exact input boundary: hcard55

`ExactH4Input.hcard55` is the line-count lower bound `55 ≤ L.card`, not a weighted cardinality sum.
For a full 13-point cover it is equivalent to the usual large-block cost bound `cost ≤ 23`.  The sharpened
highpair endpoint previously omitted this input fact even though every actual invocation has it.  The endpoint
and row-completeness interface now carry it explicitly.  This is not expected to change R1's census if the
`allrows` generation already enforces cost ≤ 23, but it removes another semantic overapproximation from the
formal obligation.  All four affected integration/interface files compile rc0 with only the three standard
axioms.

## Canonical exact-five permutation transport

The allrows generator canonicalizes each depth with nauty and therefore emits isomorphism-class
representatives, not all labeled rows.  The original exact-five row-completeness proposition was too
strong/literal: it required decoded canonical masks to equal the target large blocks exactly.  This is now
corrected.  `HighPairSupport13ExactFiveRowCompleteness` instead supplies an explicit `σ : Fin 13 ≃ Fin 13`
and requires the decoded row masks to equal the image of the target large blocks under `σ`.

Two new rc0/three-standard-axiom files close the semantic transport:

- `Fin13ImageColoringTransport.lean`: pulls a proper subtype coloring back along a finite vertex embedding;
- `ExactFiveIsomorphicRowTransport.lean`: proves completion/representation commutation across the permutation
  and transports the canonical exact-five certificate coloring back to the labeled target family.

Thus exact-five compressed witnesses may indeed be canonical row + permutation + rotation/color-regeneration
data.  This is a correctness prerequisite for using the nauty-canonical census; it does not itself solve
canonical row no-omission or kernel cost.

## Canonical allrows generation audit

`gen_biglines_allrows.cpp` has the following exact semantics:

1. It enumerates unordered large-block sets recursively by depth.  A block is any 3/4/5-subset;
   intersecting blocks may share at most one vertex because all previously covered pairs are forbidden.
2. Cost is additive and correctly uses size3/4/5 costs 2/5/9, so the `cost≤23` pruning is sound.
3. The support pruning `current support + 5*(remaining depth) < 12` is sound because each additional
   block can add at most five new vertices.
4. Blocks are vertices in an incidence graph with one point cell (0..12) and one block cell.  Consequently
   nauty isomorphism is exactly incidence-preserving vertex relabeling; block order is quotiented out.
   Block sizes are preserved because block-vertex degree is an isomorphism invariant.
5. `colorableK` is evaluated only for statistics.  Despite the variable name `chrompruned`, a failing or
   non-exact colorability result is not used to prune or emit; later scans perform the actual Colorable5
   filtering.
6. At each depth the generator canonicalizes all children and keeps one representative per nauty key.
   Therefore output rows are isomorphism representatives, never a labeled-row census.  This semantic fact is
   now reflected in the exact-five permutation-transport interface.

The abstract no-omission argument is simple and valid **if every canonical merge is sound**: every depth-d
configuration is a one-block extension of a depth-(d−1) configuration; inductively the parent isomorphism
class is represented; applying the parent isomorphism to the missing block gives an isomorphic child that the
extension loop generates; deduplication then keeps some representative of the child's class.  Cost and support
pruning cannot remove a configuration that satisfies the terminal bounds.

The kernel obstruction is the trusted nauty merge.  A proof cannot simply assume that equal canonical keys
imply isomorphism.  Witnessing every discarded duplicate is not credible at current scale: the partial run log
already shows 3,318,374 duplicates against 263,034 canonical depth-eight rows, and deeper layers are larger.
Even one witness per generated child would be much larger than the terminal census.  Thus a naive
generation-tree replay certificate is not a feasible route.

Important implications:

- Canonical row + permutation is the right row interface, but canonical row no-omission remains the hard
  mathematical/kernel gap.
- SIMD color verification can only remove the coloring-check cost; it does not address enumeration
  completeness.
- A kernel-feasible solution likely needs either a structural coloring theorem or a much more compressed
  isomorph-pruning/no-omission certificate, not merely a bitpacked replay of this generator.
- Splitting by the twenty possible size multisets under `m=6..11,cost≤23` may help expose structure, but the
  census size itself is evidence against treating row enumeration as a small finite check.

## Reflective row-completeness interfaces

`ReflectiveRowEndpointInterfaces.lean` now isolates the reduced certificate data after deterministic color
regeneration:

- exact-five: canonical row + explicit vertex permutation + rotation; large and pair colors are recomputed
  and then validated by `exactFivePackedKernelCertificateOK`;
- support-twelve split: canonical target row plus the permutation/rotation coded in `w`; split colors are
  recomputed and validated by `splitPackedPermRowCertificateOK`.

Both reductions back to the packed row-completeness propositions compile rc0 with only the standard three
axioms.  They are semantic interfaces, not kernel-production implementations.

Regression on independent sample100:

- exact-five integrated reflective checker at rotation zero: **100/100 true**;
- support-twelve integrated reflective checker using the existing sample permutations: **90/100 true**, with
  the ten false rows consistent with rows requiring a different/best rotation under the deterministic solver.

These tests validate the interface semantics.  They do not establish canonical row no-omission or production
kernel cost.

## Structural edge-coloring observations for the two dominant profiles

The exact-five pair task can be viewed as edge-coloring the uncovered-pair graph `P` with thirteen colors,
where colors 0..4 have vertex-dependent forbiddens induced by the large-block coloring, while colors 5..12
are universally allowed.  This suggests a structural route rather than row enumeration.

Useful arithmetic:

- For the eleven-triple profile, if `r(x)` is the number of incident triples, pair-graph degree is
  `d(x)=12-2r(x)`.  Thus degrees are even, `Σr=33`, and `Σd=90` (`45` pair edges).
- For nine triples plus one quadruple, if `q(x)` is membership in the quadruple and `t(x)` counts incident
  triples, `d(x)=12-2t(x)-3q(x)`.  Again `45` pair edges.
- For an uncovered pair `uv`, the initial exact-five list size is at least `13-r(u)-r(v)` in the all-triple
  profile, equivalently `1+(d(u)+d(v))/2`.

Consequences and obstacles:

1. Colors 5..12 give nine universally safe colors.  If one could prove `P` has chromatic index at most nine,
   the entire mixed-avoidance problem would disappear.  Vizing alone is insufficient unless `Δ(P)≤8`.
   Samples often have `Δ=8`, but support thirteen by itself permits degree ten.
2. `P` is sparse (`45` edges on thirteen vertices), so class-I/II structure may still make a nine-high-color
   theorem possible even when `Δ` is nine or ten.  This is a promising targeted theorem for the two dominant
   profiles.
3. A naive greedy list-size condition fails.  In the exactfive sample100, no row satisfies the simple
   edge-by-edge condition `|L(uv)| > max(d(u),d(v))` for all edges.  Any structural proof must exploit the
   linear-space complement, not just worst-case line-graph degree.
4. Nevertheless the degree/list relation is strong: high-degree vertices have low large replication and hence
   long lists.  This inverse relation is the structural reason MRV greedy may be universally successful and
   is worth formal analysis before falling back to canonical enumeration.

This does not yet yield a theorem, but it gives a concrete target: prove a nine-high-color or thirteen-color
list-edge-coloring lemma for complements of mostly-triple linear hypergraphs with the above degree sequences.

## Static span-descending split solver audit

R1's static scanner is semantically aligned with the Lean split domain.  For bit positions `0..11`
(positive positions `1..12`) it uses exactly `{0..mn} ∪ {mx+1..11}`, matching pointwise splitness.
Residual rotation and completion pair order also match the packedpermutation/converter semantics.
Variable order is stable span-descending; there is no MRV, backtracking, or forward checking.  The only
constraint propagation is the trivial exclusion of colors already used at neighboring assigned lines.

Independent Python replication of mode0 (`highmin`, then `lowmax`) on split sample100:

- at least one successful rotation: **99/100**;
- every successful assignment independently passed splitness and properness validation: **99/99**;
- first successful rotation distribution: rot0 77, rot1 7, rot2 4, rot3 3, rot4 3, rot5 1, rot6 2,
  rot8 1, rot9 1.

This confirms that the scanner is not merely a malformed heuristic.  However static mode0 is not universal
(R1 reports 692 full-census failures), and the attached scanner only defines mode0.  The five-mode static
portfolio still needs exact audit of its remaining color priorities.  Even if universal, it solves only color
regeneration, not canonical row completeness.

A structural observation from successful assignments: colors tend to be boundary-adjacent.  Lines reaching
the right endpoint often use a low-index high-side color determined by their minimum endpoint, while inner
lines often use the low-side color just beyond their maximum endpoint.  This is the correct direction for a
proof, but a naive universal boundary rule is already invalid because intersecting large blocks and missing
pair lines create conflicts.

## Static portfolio exact-rule audit

The updated portfolio scanner exactly matches R1's stated five color priorities.  Independent Python
replication on split sample100 gives:

- success under the deterministic `(rot outer, mode inner)` search: **100/100**;
- independent splitness/properness validation of the resulting assignments: **100/100**;
- rotation histogram: rot0 89, rot1 3, rot2 5, rot3 2, rot5 1;
- mode histogram: mode0 79, mode1 11, mode2 6, mode3 3, mode4 1.

Mode4 is indeed only a global min/max available choice based on whether the line is closer to the left or
right boundary; it is not a nearest-boundary color rule.

Certificate-format consequence: mode need not be stored.  Since the search order is fixed, the Lean solver
can replay modes for a supplied rotation and recover the same first successful mode.  Even rotation is a
compute-saving hint rather than a semantic necessity: a fully deterministic solver could scan rotations
itself.  Given kernel cost, storing rotation may still be worthwhile, but the certificate's mathematical
content is approaching canonical row alone.

This still does not address canonical row completeness.

### Correction and cyclic baseline observation

The first independent portfolio replication incorrectly used arithmetic `sum` instead of bitwise union to
compute the missing support vertex.  Corrected sample100 statistics are stronger: success still **100/100**,
valid **100/100**, rotation histogram rot0 **90**, rot1 **9**, rot2 **1**; mode histogram mode0 **84**,
mode1 **4**, mode2 **6**, mode3 **3**, mode4 **3**.  This correction does not affect R1's C++ census.

A key structural baseline: on the pair-only complete graph `K12`, all static modes reproduce the cyclic
round-robin edge coloring

\[
  c(i,j) \equiv i+j+1 \pmod {12}
\]

for zero-based vertices.  Thus the static solver is not an arbitrary heuristic; on the pure pair backbone it
recovers the canonical cyclic coloring.  For completion instances, large blocks perturb that backbone.  A
triple of consecutive positive positions `{x,x+1,x+2}` is exactly closed under the reflection associated
with the cyclic color of its endpoints, so cyclic-safe large blocks and arithmetic-progression structure are
natural proof targets.  Sample assignments are not uniformly cyclic after perturbation, so this is not yet a
theorem, but it gives a precise explanation for why span/boundary ordering is effective.

## Lean static portfolio and negative exact-cyclic result

R1's `Split12StaticGreedyReflective.lean` sha256
`7fae37186d3ef9f0625b2a9da72f240862e55fec4bdc2c1245c110e8d397fb96` compiles locally rc0.  Its stable span
ordering, low/high decomposition, mode0–6 priorities, and fixed-rotation mode search match the C++ scanner.
Independent regression using regenerated static rotations hit `(0,0)`, `(1,1)`, and `(2,0)`; all three full
`splitPackedPermRowCertificateOK` evaluations returned true.

The exact cyclic-construction hypothesis is negative.  If every pair line is forced to use
`c=i+j+1 mod 12`, and large blocks may only use reflection-closed/loop-safe colors, then **0/100** sample rows
are feasible in any residual rotation.  Thus static greedy is only a round-robin-backbone-plus-perturbation
phenomenon.  Future structural work should target direct span-layer induction/invariants, not reflection closure
alone.

## ExactFive degree/list inverse experiment

The high-color escape count is corrected: pair colors are `0..12`, large colors are `0..4`, hence only
**eight** colors `5..12` are universally mixed-safe.  A direct high-color-first greedy performs poorly.

Independent list-edge experiments on exactFive sample100, fixing the certificate's large colors and ignoring
all geometric split constraints (which exactFive does not have):

- input pair order + minimum available color: 73/100;
- endpoint degree-sum descending + minimum color: 95/100;
- larger endpoint-availability-sum first + minimum color: **99/100**;
- same ordering + low-max color: 98/100;
- an eight-ordering/five-priority static portfolio: **100/100**.

This strongly supports the degree/list inverse as the right structural direction.  High-degree vertices have
few incident large blocks, hence few forbidden low colors; low-degree vertices have smaller palettes but also
smaller demand.  The sign of the greedy heuristic is important: high-first is bad (best 50/100), while
minimum/low-max is strong.  Thus the mechanism is not merely spending universally safe colors; it is using
locally available low colors early and preserving high colors as global slack.

Correction: the 99/100 ordering is **descending** endpoint availability-sum (larger palettes/slack first), not
ascending or more-constrained-first.  R1 independently confirmed that sample100 packedLarge equals deterministic
large-greedy output, so the fixed-certificate caveat disappears on the sample.

The strict cyclic closure route is therefore retired.  The best structural target is now a list-edge-coloring
lemma driven by the inverse relation, probably with a small amount of local recoloring rather than a single
fixed greedy rule.

## Corrected inverse-degree random baseline and static scan significance

An earlier random-graph baseline used the wrong degree sum and is retracted.  In the dominant all-triple
support13 profile, total pairs are `C(13,2)=78`; eleven triples cover33 pairs, leaving45 residual pair edges
and degree sum90.  Vertex incidence `t` still gives degree `12-2t` and available palette lower bound `13-t`,
so slack remains `1+t`.

Corrected random baseline: random simple graphs with degree sum90, even degrees `12-2t`, and random forbidden
low sets of size `t` had minimum-color failures in 3/290 trials under descending availability order, but the
five-color-priority static portfolio succeeded in **0/290**.  This ignores large-block geometry, so it is only
evidence for the inverse-slack list-edge structure, not a proof of the actual rows.

R1's full exactFive scan is much stronger: an eight-ordering/five-color static portfolio succeeds on
**6,014,014/6,014,341** rows with only327 failures, all without backtracking or forward checking.  Moreover all
287 failures in chunk x00 are rescued by some rotation.  Because rotation leaves degrees and availability sizes
invariant, this rescue is a tie-order effect, not a new mathematical constraint.  If the remaining40 failures
are also rescued, exactFive color regeneration becomes rotation+static replay with zero patched rows.

This is now the most credible structural route: the inverse-slack palette relation is strong enough that only
deterministic tie-order pathologies remain.  It also suggests a round-robin/list-edge explanation.  The residual
pair graph is `K13` minus the internal pairs of linear large cliques; each incident triple removes exactly two
potential edge-color incidences at a vertex, which is precisely where the inverse degree/palette relation comes
from.  Strict cyclic closure is still false, but flexible list-edge recoloring remains plausible.

## Support12 static exceptions and permutation format

R1's two cyclic-static failures are independently validated in Lean.  For rows987960 and1056236, the supplied
full-permutation witnesses make `staticPortfolioSplitColors` return some colors, and the complete
`splitPackedPermRowCertificateOK` chain evaluates true for both.  Thus the failures are cyclic-order artifacts,
not mathematical obstructions.

Format consequence: the static solver itself needs only the relabeled certificate blocks.  A compressed witness
can still use cyclic rotations as the default low-entropy hint, with a tiny exception table of full permutations
for the two rows.  It should not be reinterpreted as requiring full permutation entropy for every row.  Packed
`w` currently uses65 bits per row, while a permutation-index encoding of residual permutations would need only
about29 bits plus the missing vertex; but because there are only two exceptions, this optimization is minor.

## ExactFive static Lean audit caveat

`ExactFiveStaticGreedyReflective.lean` compiles rc0 and its ordering/mode/fallback semantics match the scanner.
However the C++ full scan computes large colors with a backtracking MRV solver, while the Lean compressed
specification uses deterministic large greedy.  Therefore the reported static-pair success rate is not yet a
joint large-greedy+static-pair rate.  A joint census is required to determine whether the54,150 large-fallback
rows need explicit packedLarge patches or exact reproduction of the backtracking solver.

## Fixed-large r2 list-edge certificates: full finite coverage

Using the main session's exact `r2exact5_rows.txt` (35,214 canonical exact-five r2 rows, each with one exact-five
large-block coloring), the fixed-large list-edge static portfolio was independently scanned.  In canonical coordinates
35,210/35,214 rows succeed.  The four failures (rows26, 2117, 21610, 30765) are all rescued already by rotation1,
so cyclic rotation gives full35,214/35,214 coverage.  No second large coloring or explicit exceptional color patch
is needed.

The exact no-edge8 example occurs at file line16717 rather than16716.  Its peeled-core statement is confirmed:
all56 completion lines have conflict degree at least15.  However it is not an overfull-converse counterexample:
the q=11 subset `{2,...,12}` contains41 residual pair edges, exceeding the8-color capacity40.  It is a direct
overfull obstruction.  The sorted degree vector `2,2,6,8×10` characterizes132 such negative all-triple rows in the
scan.  Nevertheless its fixed-large list-edge coloring succeeds immediately under ordering0/mode0.

A full explicit bitstream certificate table was generated with fields
`row nblocks packedBlocks packedLarge4 packedPair4 rot om cm`.  Python bitwise validation passed all35,214 rows;
pair-edge counts are45 for35,088 rows and48 for126 rows.  The first100 rows, including rotation-rescued row26,
pass the Lean direct shared-accumulator checker by `rfl` in5.68s total, about47ms/row after subtracting the
approximately0.97s import baseline.

The raw explicit bitstream sizes are about1.66MiB including packed blocks, or0.94MiB for only large+pair colors if
canonical row regeneration supplies blocks.  Therefore for this35k finite r2 lane, explicit pair colors are preferable
to static pair regeneration: static replay saves less than1MiB but adds kernel reduction cost.  Compression efforts
should focus on canonical row identity/catalog completeness and conditional color-only checkers, not on eliminating
pair-color nibbles.

## Shared-accumulator bitstream simplification

The separate large/pair accumulators plus mixed-avoidance test can be replaced exactly by one shared13-segment
color-class accumulator.  Since large colors are0–4 and pair colors range0–12, cross-type disjointness in the
shared accumulator is exactly mixed avoidance; high pair colors5–12 have no large lines.  A local prototype using
this simplification passed100 unique explicit rows in about45–47ms/row.  It also needs the block range check
`m < 8192`; otherwise high lane bits13–15 can bypass popcount/coverage but enter properness masks.

For production integration, input size/linearity need not be reverified when row identity matches a target family
whose endpoint hypotheses already supply those properties.  A conditional color-only checker still needs coverage
grid union to identify uncovered pairs, but can omit popcount, range, collision rejection, and duplicate validation.

## r1-priority case split and colorable4 edge-nine reduction

The mixed r1+r2 coexistence issue has been formalized.  `HighPairSupport13CaseArchitecture.lean` now contains
`HasR1HighPairVertex`, an r2-only exact-five endpoint with the additional hypothesis that no r1 high-pair vertex
exists, and a compiled reduction that prioritizes r1 vertices before invoking r2.  This aligns the353,859-row
r2-only scan semantics with the formal endpoint; mixed rows are legitimately assigned to r1.

The colorable4 subcase has a correct disjoint-palette reduction, in contrast to the false universal pair8 route.
`HighPairEdge9ColorReduction.lean` proves that a proper large-block four-coloring plus a proper nine-edge-coloring
of pair blocks yields the required thirteen-color proper coloring, using palettes0–3 and4–12.  The theorem compiles
with only the standard axioms.  Thus exact-chromatic5 rows are the only ones requiring mixed list-edge certificates;
colorable4 rows can use ordinary nine-edge-coloring regeneration or certificates.

Kernel-cost boundary: the OMA checker allows30 minutes for the submission compile.  Even the current45–47ms/row
bitstream checker would cost about25–28 minutes for35k rows before catalog/no-omission overhead, so direct rowwise
kernel evaluation is at the edge of feasibility.  Batching or structural regeneration is still necessary, but the
colorable4 lane's pair data is too large to store explicitly; rotation+static/dynamic regeneration hints are the
appropriate compression there.

## Line-layout bitstream lower bound

A lower-bound kernel-cost prototype removes all coverage convolution and78-position control flow: packed large-line
masks, packed pair-line masks, and packed colors are supplied directly, so the checker only enforces palette bounds
and shared-color-class properness.  With tight13-bit lanes for both input lines and the shared accumulator, the
first100 unique r2 exact-five rows compile by independent `rfl` examples in1.88–1.89s total, or about9ms/row after
subtracting the approximately0.97s import baseline.  Thirteen-bit input lanes cost the same as sixteen-bit lanes and
are preferable because they save data.

Negative comparisons: replacing the sequential shared union by union+popcount-count validation costs4.12s/100;
using bitwise OR instead of addition in the accumulator costs2.33s/100; a wide per-vertex count-lane accumulator is
much worse.  A nested-list batch100 test costs3.06s because tuple/list projection overhead exceeds any sharing benefit,
so independent row examples or a flatter batching representation remain preferable.

Extrapolated color-validation cost for35,214 exact-five rows is therefore about5.3 minutes rather than25–28 minutes.
The dominant unresolved kernel costs are now row identity, canonical-layout generation, and no-omission.  A catalog
that constructively supplies each row's uncovered-pair layout is the correct architecture; attempting to recompute
coverage by convolution in every row wastes roughly4× kernel time.

All318,416 labeled colorable4 pair graphs in the witness file are distinct as labeled graphs, so direct labeled-layout
deduplication is impossible.  Isomorphism-class sharing may still compress data, and if coloring transport is proved
propositionally through the row isomorphism rather than recomputed rowwise, it could also reduce kernel cost.  This
needs a canonical pair-graph census and does not solve row completeness by itself.

## Colorable4 residual exclusion and restricted high-nine exact-five interface

Two semantic audit results substantially simplify the highpair r2 lane.

First, colorable4 rows cannot occur in the residual H4 endpoint when their completed pair graph has maximum degree at most eight.  `IsH4PeeledCore` contains `¬ H4PackagedColoringExists L S`; but a large-block four-coloring plus `corePairDeg(v)≤8` gives `4+corePairDeg(v)+1≤13`, exactly the packaged witness.  Since `S⊆L`, an ambient/full pair-degree cap of eight implies the core cap.  Thus the318,416-row colorable4 finite scan is an overapproximation of rows already excluded from the residual endpoint.  The compiled arithmetic exclusion theorem is `HighPairColorable4ArithmeticExclusion.not_isH4PeeledCore_of_largeColorable4_pairDeg_le_eight`, with standard axioms only.

Second, a full35,214-row exact-five experiment found a stronger pair-coloring pattern than the mixed thirteen-color list-edge problem: every row has a proper pair-edge coloring using only actual colors `4,...,12`, where color4 is forbidden at vertices belonging to color4 large blocks and colors5–12 are unrestricted.  The scan used backtracking/MRV and succeeded for35,214/35,214 rows; random output witnesses were independently range/avoidance/properness validated.  If structurally proven, this eliminates the exact-five finite pair-coloring certificates.  Even if not, certificates only need one restricted low color rather than all five low colors.

The exact reduction interface is compiled in `HighPairRestrictedHigh9Reduction.exists_coloring_of_large5_restrictedHigh9`, again with standard axioms only.  `SimpleGraphVizing.lean` is a standalone extraction of the previously verified simple-graph Vizing proof and compiles in about5 seconds; `HighPairVizingEdge9.lean` instantiates it for maxdeg8 pair graphs.  These Vizing artifacts are now backup/direct-region infrastructure rather than the residual colorable4 mainline.

## Exact-five low-matchings plus residual Fournier certificates

R1 subsequently found a much stronger finite certificate family for all35,214 exact-five rows: each uncovered pair edge is either assigned one low color0–4 or left residual.  The low edges satisfy large-color avoidance and each low color class is a matching; the residual graph has maximum degree at most eight and its degree-eight vertices induce a forest.  This is precisely the data needed by the already formalized peeled Match-Absorb-Fournier theorem `E19H4Core.color_of_match_absorb_fournier`, so no high-color edge certificate has to be stored or checked.

Independent validation of the canonical j-outer/i-inner conversion passed35,214/35,214 rows with zero failures.  Row lengths remain45 pair edges for35,088 rows and48 for126 rows.  Low-edge counts are min4, max17, average13.440478 per row; low color counts are `0:62579, 1:74447, 2:82033, 3:110035, 4:144199`.  The labeled row multiset exactly matches the original exact-five row file including large colors, though ordering differs.

The original solver emitted edges in i-outer/j-inner order, which causes total false positives under the Lean canonical order; the handoff copy `r2exact5_fournier_lowcert_jorder.txt.gz` has been converted to Lean `pairMasks` order and revalidated.  This ordering convention is production-critical.

Residual critical-set sizes are `0:33065, 1:2104, 2:40, 3:5`.  Thus93.9% of rows already have residual maximum degree at most seven, where ordinary Vizing would suffice; for the rest the induced critical forest check is trivial because the critical set has at most three vertices and only the three-vertex case requires excluding a triangle.  Explicit elimination-order witnesses are therefore unnecessary for kernel production.

A compact certificate format should store, per row, a canonical-order low-position bitmask (45 or48 bits) plus three bits per low position, rather than a six-symbol stream.  Using the measured average13.44 low edges gives about85.3 bits per row, or roughly370KiB binary for all rows, versus about580KiB for a fixed three-bit six-symbol stream and about756KiB for restricted-high9 explicit colors.  Large-color digits and row/layout identity are additional but comparatively small.  The decisive gain is kernel/semantic rather than data size: all high-edge coloring is supplied by Fournier's theorem instead of rowwise certificate validation.

A structural observation may help eventually eliminate the finite lane.  In the dominant depth11 rows, all large blocks are triples.  Since the family is linear, those triples are edge-disjoint as triangles in K13; the pair graph is exactly K13 minus these11 edge-disjoint triangles.  Exact-five rows therefore ask for a restricted edge-coloring theorem about leave graphs of edge-disjoint triangle families, with low colors available only outside the correspondingly colored triangle classes.  Support13, minimum large incidence2, and11 triples imply total incidences33 and excess incidence only7 above two per vertex, so replication/degree profiles are extremely constrained.  This is a promising structural route, but it is not yet a proof.

A canonical-order compressed prototype has now been generated and semantically roundtrip-validated: `r2exact5_fournier_compressed_prototype.txt.gz`.  Rows follow the original exact-five enumeration order.  Each line is `row npairs lowmask_hex lowcolors_hex`; lowmask bit `e` is set exactly when canonical pair edge `e` is low, and low colors are packed consecutively as three-bit little-endian values in increasing low-edge order.  The measured payload is exactly3,004,887 bits, or375,611 bytes (366.8KiB), before large colors/row-layout data.  All35,214 rows decode exactly to the validated j-order lowcert and pass forbidden/matching/residual-degree/forest validation with zero failures.

### Critical-scan elimination observation

A further production simplification follows from the degree semantics.  Since the original pair graph already has maximum degree at most eight, a vertex has residual degree exactly eight exactly when its original pair degree is eight and it is incident to no low edge.  Consequently, every pair-graph edge between two critical vertices is automatically residual: neither endpoint has any low incident edge.  The critical induced residual graph is therefore just the critical induced subgraph of the original pair graph.

If the canonical catalog supplies the original pair adjacency bitmask (or equivalently a verified covered grid), the kernel does not need a second scan over pair edges to validate the forest condition.  Critical sets of size at most two are automatically forests; for size three it suffices to query the three original adjacency bits and reject a triangle.  Degree validation can also use catalog-supplied original pair degrees: scan only the sparse low edges (average13.44 per row rather than average31.6 residual edges), compute low incidence, and subtract from the supplied original degree vector.  Together with catalog-supplied uncovered endpoint layout, this removes the coverage convolution, fixed78-pair scan, and critical-edge scan from the row certificate checker.

## Concrete Fournier instantiation and direct-low-edge kernel format

The abstract list-edge/Fournier reduction has now been instantiated with the real formalized theorem rather than left as a hypothesis.  `HighPairFournierConcrete.concreteFourierEdgeColoring` proves the reduction's `FournierEdgeColoringTheorem` interface by direct application of `E19Fournier.fournier_edge_coloring` at capacity8.  `pairListColoring_of_lowMatching_concreteFourier` therefore gives a concrete chain from a low matching certificate plus residual degree/forest hypotheses to `PairEdgeListColoring`; both compile with only `propext`, `Classical.choice`, and `Quot.sound`.  The local checkout needed a lightweight reconstruction of `HighPairR1R2Reduction` because the original interface file had not yet been shared; that reconstruction should be replaced by the authoritative version when the main session publishes it.

R1's production kernel ablation further reduces the exact-five finite fallback to about13.1ms/row, or roughly7.7 minutes for35,214 rows.  The best format is direct fixed-width low-edge records: bits0–3 endpoint `u`, bits4–7 endpoint `v`, bits8–10 low color.  Catalog data supplies uncovered-pair adjacency and degree-eight masks, so the checker validates each low edge by O(1) adjacency lookup, maintains low-color matchings, computes the critical mask as untouched original degree-eight vertices, and performs only a rare O(1) triangle test.  The full direct11 table has473,293 low records and about635.5KiB payload.  This is larger than the compressed lowmask+3bit format (366.8KiB) but approximately halves kernel time; both remain comfortably within the artifact-size budget.

## Modular-factor exact-five witnesses, 128-bit corrected audit

A subsequent audit uncovered a serious bitmask-width trap in a first modular-factor prototype: canonical pair positions range up to77, so a `uint64` mask cannot represent all factors and shifts at positions64–77 are undefined.  After correcting the implementation to `unsigned __int128`, the stronger modular-factor route still covers every r2 exact-five row.

For all35,214 rows there is a choice of five round-robin factors such that selecting, for each color, the factor edges that are uncovered and whose endpoints avoid the same-colored large-block support gives a valid MAF/Fournier precoloring.  Independent Python validation passed35,214/35,214 rows: selected edges are uncovered, color-compatible, automatically matchings because each factor is a matching, residual degree is at most8, and the critical induced residual graph is a forest.  Selected low-edge counts are only min2, max11, average5.142 per row.  Critical-set sizes are `0:2816, 1:8310, 2:14317, 3:9771`; no row needs a critical set larger than three.

The witness table `r2exact5_factor_subsets128.txt.gz` uses the original exact-five row order.  Each row stores a20bit word whose five nibbles give the factor index assigned to large colors0–4.  Factor `r` consists of `(r+z,r-z) mod13` for `z=1..6`.  The fixed factor tuple `(0,1,2,3,4)` already works for23,482 rows; all remaining rows are covered by fallback subsets.  Thus the finite terminal payload can be at most about11 bits per row for a subset index plus large colors, dramatically smaller than both direct11 low-edge records and the lowmask+3bit format.  Kernel checking also becomes more structured: scan only the30 factor edges per row, derive selected low edges deterministically, and invoke the concrete Fournier chain.  This should supersede arbitrary lowcert formats unless a hidden core/full-pair semantic mismatch is found.

The noncore-pair caveat does not invalidate these witnesses.  If a selected pair lies outside the peeled core it can simply be dropped: the noncore pair was not counted in core residual degree anyway, so core residual degrees do not increase.  Full-pair validation is therefore conservative for the degree/forest conditions, though production validators should still restrict selected `N` edges to the core when instantiating the Lean MAF theorem.

### Direct11 row-order clarification

The originally circulated `r2exact5_lowedges_direct11.txt` is not in canonical `r2exact5_rows.txt` row order; it follows the lowcert file order.  The row multiset is exactly the same and there is no hidden rotation or vertex permutation.  For example lowcert row0 is canonical row144, while canonical row0 occurs at lowcert row132.  Thus validating direct row0 against canonical row0 correctly fails, but this is an integration alignment issue rather than a witness soundness bug.

A corrected `r2exact5_lowedges_direct11_canonicalorder.txt.gz` has been generated by exact row-key reordering.  All35,214 rows and473,293 records pass canonical-metadata range, uncovered-pair, forbidden-color, and matching checks, including the first10 rows.  Nevertheless the corrected modular-factor format remains preferable because it is much smaller and more structured.

## Stored-permutation kernel-cost warning and no-isomorphism alternative

A small Lean microbenchmark indicates that permutation application is a serious kernel-cost risk.  Applying a packed13-vertex permutation to one size3–5 block costs roughly2ms per block in kernel reduction, even when the block is supplied as a packed vertex list; unrolling gives only a modest improvement.  If each of347,593 duplicate edges requires applying a permutation to every block of a tuple, the total cost could reach tens of minutes or hours, dwarfing payload concerns.  Weighted permutation structure is favorable in principle—the average minimal transposition count is only3.28—but bitwise permutation in the Lean kernel remains expensive.

This motivates comparing a different catalog architecture: do not quotient generation up to isomorphism at all.  Isomorphism dedupe is only compression, not a mathematical requirement.  A labeled positive catalog needs no transition permutation witnesses; any labeled target prefix can hit it directly, and only terminal rows may need one permutation transport.  The payload may be broadly comparable to canonical-catalog-plus-permutation artifacts, while kernel runtime could be much lower.  Production selection should therefore compare kernel time for (A) canonical catalog plus full-tuple stored-permutation validation, (B) canonical catalog with parent reuse or new-block-only validation, and (C) no-isomorphism labeled positive catalog, rather than comparing payload alone.

### Factor-subset dictionary compression

Only74 distinct factor tuples occur in the corrected35,214-row witness table.  A frequency-ordered dictionary plus one byte per row therefore suffices: payload is about35,214 bytes for ids plus222 bytes for74 twenty-bit dictionary entries, roughly35KiB total before large colors and row identity.  The most frequent tuple `(0,1,2,3,4)` covers23,482 rows; the next two cover4,513 and3,161 rows.  Files `r2exact5_factor_subset_ids.txt.gz` and `r2exact5_factor_subset_dict.txt.gz` record this production-shape compression.  This makes terminal-witness payload essentially negligible; canonical generation/no-omission and kernel time are the only significant remaining costs.

## Fixed-factor witnesses after color-label absorption

The subset-search witness format was still unnecessarily pessimistic because it assigned sorted factors to the arbitrary input color labels.  Allowing all120 factor/color assignments shows that the fixed factors `(0,1,2,3,4)` suffice for every one of the35,214 r2 exact-five rows.  The successful assignment can be absorbed into a permutation of the large-block color labels: if input color `c` uses factor `perm[c]`, recoloring every such block to `perm[c]` makes new color `k` use fixed factor `k`.

The resulting `r2exact5_recolored_large_fixedfactor.txt.gz` was independently validated for all35,214 rows.  The recolored large colorings are proper; fixed-factor selected edges are uncovered, endpoint-compatible and matchings; residual degree is at most8; and the critical induced residual graph is a forest.  Low-edge counts are min2, max11, average5.267; critical-set sizes are `0:3110, 1:8930, 2:14254, 3:8920`.

Consequently the exact-five finite terminal payload needs no factor subset or permutation bits at all: only the large-block coloring must be represented, while factors0–4 are public constants.  Kernel checking scans only30 fixed factor-edge candidates per row and needs no dictionary lookup.  This supersedes both direct11 low records and subset-id compression, and is strong evidence for a purely structural fixed-factor theorem.

## Fixed-factor permutation success distribution

Counting all120 assignments of fixed factors0–4 to color labels gives an unexpectedly large success margin. Across the35,214 r2 exact-five rows, every row succeeds; the number of successful assignments per row ranges from12 to120, with average88.4791/120 (about73.7%). Total successful row/assignment pairs are3,115,702.

This distribution strongly supports a structural averaging proof: a random factor/color assignment succeeds with high probability for every observed row, and even the worst row retains12 successful assignments. The remaining mathematical task is to turn the local hit/failure geometry into a rigorous lower bound, including the small critical-forest allowance.

## Full-forest fixed-factor assignment distribution and Lean interface

Using the exact induced-forest criterion (critical vertices have zero low incidence, hence critical residual adjacency is just original pair adjacency), the120 fixed-factor assignments per row give:

- all35,214 rows solved;
- minimum12 successful assignments in a row;
- mean89.6673 successful assignments per row;
- total successful pairs3,157,545.

This exactly matches the independent full-forest recount and replaces the earlier conservative count.

`FixedFactorStructuralReduction.lean` now records the proposition-level interface: factor membership, two-endpoint color avoidance, uncoveredness, canonical fixed-factor low assignment, and the exact matching/degree/forest certificate obligation.  Its composition with the concrete Fournier chain and `Large5PairListCertificate` compiles with axioms only `propext`, `Classical.choice`, and `Quot.sound`.  The remaining mathematical theorem is precisely `FixedFactorStructuralSolution`: existence of a proper large-block coloring satisfying that certificate.

## General maximal-matching route: exact-five enumeration eliminated

The fixed-factor/modular method is superseded by a much simpler structural construction.  Let `H` be the original pair graph induced on degree-eight vertices and take any maximal matching `M` of `H`.  In the r2 exact-five lane every degree-eight vertex has large incidence exactly two and both incident blocks are triples, so it uses at most two large colors.  Hence every edge `uv` of `M` has at least one of the five large colors absent at both endpoints and can receive that low color.  Since `M` is a matching, all low color classes are matchings.  Hit degree-eight vertices drop to residual degree seven; unhit degree-eight vertices remain critical but are independent by maximality of `M`, hence form a forest.  The ordinary concrete Fournier chain finishes.

An independent Python implementation of this construction, using only the input proper large coloring and a deterministic greedy maximal matching, validates all35,214 r2 exact-five rows with no failures.  Matching sizes are `1:36, 2:1693, 3:14667, 4:18462, 5:356`.  This is evidence for the finite data, but more importantly the construction itself is a general finite-graph argument and does not require enumeration, modular arithmetic, fixed factors, canonical closure, or terminal certificates.  The remaining proof obligations are purely structural: maximal matching existence/independence, the r2 degree-eight incidence lemma, and the color-avoidance glue.

## Hidden global-degree interface resolved

The maximal-matching construction initially appeared to need an extra global core-pair-degree cap not present in `ExactFiveR2OnlyCertificateEndpoint`.  That gap is actually already implied by the endpoint hypotheses.  For any vertex with core pair degree at least eight, support thirteen excludes r0 by `highPair_support13_r1_or_r2`; the r1 alternative contradicts `¬ HasR1HighPairVertex`; hence the r2 alternative holds, giving ambient pair degree exactly eight.  Since core pair edges are a subset of ambient pair edges, core degree is at most eight.  Therefore every core degree-eight vertex is automatically in the no-r1/r2 regime and has at most two incident large colors.  No endpoint modification is needed.

Existing infrastructure is stronger than initially apparent: `highPairDegree_local_cases_refined` already formalizes the exact two-triple structure, `HighPairVizingEdge9` already contains the ambient no-r1 degree-cap argument, and `ExactFivePairCertificateGlue` reduces the final target to a proper large five-coloring plus endpoint-avoiding pair thirteen-coloring.  The maximal-matching construction fits this certificate shape directly.

## Shift-free enlarged Hindman extension compiled

`HindmanEnlargedLineShiftFree.lean` weakens the enlarged-line side condition from the strict requirement that the distinguished residual line shift to the top color `n` to the exact necessary condition: its shifted color must merely avoid every outside-star color `x-1`.  The theorem compiles cleanly with axioms only `propext`, `Classical.choice`, and `Quot.sound`.

This matches the existing computational `shiftFreeMask`/`splitCertificateShiftFreeDistinguishedOK` interface.  Consequently the r1 residual requirement is not “distinguished line must have color zero”; color zero is only a sufficient way to shift to the top color.  The true residual theorem is the existence of a split coloring whose distinguished line is shift-free, a substantially weaker and more plausible support12/r1 target.

## Generalized maximal low-colored subgraph route

A potentially unified alternative to both enlarged-Hindman/r1 and r2-only maximal matching emerged.  For each exact-five row, fix a proper large five-coloring and give each uncovered pair edge the list of low colors absent at both endpoints.  Choose a maximum-cardinality properly list-edge-colored subgraph using the five low colors.  The desired properties are:

1. every vertex has low incidence at least `max(0,pairdeg-8)`, so the residual pair degree is at most eight;
2. critical residual degree-eight vertices induce a forest.

Exact CP-SAT experiments found no counterexample:

- depth9 mixed support13 rows: first 150/150 exact maximum solutions pass both properties;
- depth10 mixed support13 rows: first 500/500 pass, critical counts `0:475, 1:25`;
- depth11 mixed support13 rows: first 200/200 pass, critical counts `0:181, 1:19`;
- production r2-only rows, first 5000 rows using row-supplied large colors and randomized greedy maximal solutions: 5000/5000 pass, critical counts `0:4990, 1:10`.

The consistent absence of critical vertices of degree at least two is explained by a plausible list/capacitated analogue of Puleo's maximal `k`-edge-colorable subgraph theorem (arXiv:1510.07017).  Let `f(v)` be the number of large colors incident at `v` (equal to `largeRep(v)` in a proper coloring) and `D(v)=f(v)+lowdeg(v)`.  Critical residual vertices in the mixed exact-five setting always have `D(v)≤3` (deg8/r2 or r1-size5, deg9/size3, deg10/size4).  If the Puleo deficiency inequality adapts to phantom/forbidden colors, two critical residual neighbors would each contribute at least one to the deficiency sum; a critical vertex with two critical neighbors would violate the inequality.  Thus the critical induced graph would have maximum degree at most one, hence automatically be a forest.

The main unresolved mathematical lemma is degree-demand: excluding undercovered deg9/10 vertices.  Puleo's inequality implies such a vertex would have mostly saturated neighbors (`D=5`).  Tight valid examples do occur with all residual neighbors saturated when `D=3` and two missing colors, so the proof must use the sharper threshold `D≤2` with three or four missing colors, plus the exact linear-space geometry.  This “saturation neighborhood impossible” counting lemma is now the central obstruction.

Important implementation observation: the already accepted `R_Erdos19_erdos_19_R2_H2_R1_H1_R1.lean` file contains extensive Vizing fan/Kempe machinery (`vizing_insert_edge`) and the Fournier proof.  The needed list/capacitated Puleo theorem should be built by adapting that machinery rather than starting fan proofs from scratch.

## StrongLowMatching refinement and exact-three-color obstruction

The mainline endpoint has now sharpened to a strong low-matching requirement: choose a proper large five-coloring and a partial low-edge list-coloring so that every vertex has low incidence at least `pairdeg-7` (deg10 demand3, deg9 demand2, deg8 demand1), hence residual maximum degree at most seven and the forest condition is vacuous.

Independent reconstruction confirms very strong computational evidence:

- exact CP-SAT five-color strong model: depth11 mixed support13 rows first 200/200 feasible;
- randomized greedy five-color strong model: depth11 first 300/300 feasible; first single-pass attempt already succeeds about 96%;
- solution abundance is high: in 30 sampled depth11 rows, CP-SAT enumeration hit the cap of 100 solutions in every row;
- uncolored degree-demand alone is extremely easy: randomized maxdegree-three greedy succeeded in depth11 first 1000/1000 rows.

However, a natural compression is false.  It is **not** always possible to use only three global low colors/three matching layers.  Enumerating all ten three-color subsets in depth11 mixed rows 1–100 gave 86 rows with some feasible three-color subset and 14 rows with none.  All 14 remaining rows were feasible with some four-color subset.  Explicit row with no three-color subset but feasible in five colors:
```
[7, 25, 224, 290, 268, 580, 1538, 1160, 1060, 2113, 4168]
```
Thus the correct structural target is at most “maxdegree-three low subgraph list-edge-colored using up to four/five shared colors,” not literally three matchings.

The uncolored layer has a clean independent graph-theoretic reduction.  In complement form: if `C` is a 13-vertex simple graph of minimum degree at least two and is not 2-regular, then its complement should contain a spanning subgraph `H` of maximum degree at most three such that every vertex with `deg_C=2,3,4` receives H-degree `3,2,1` respectively.  The all-2-regular case is a genuine parity obstruction: it would require a 3-regular graph on 13 vertices.  In the exact-five geometry that case is impossible because it would require the size-three large blocks to partition 13 vertices.  This is now a clean candidate for a specialized `(g,f)`-factor or constructive exchange proof, but no Lean proof yet.

The inverse-correlation identity is central: for high vertices `pairdeg+excess=12`, so strong demand is `pairdeg-7 = 5-excess`.  Since `excess` is the sum of `size-1` over incident large blocks and `largeRep=f`, one has `excess≥2f`, hence demand `≤5-2f`, strictly below the `5-f` colors not forbidden at that vertex.  This slack is the main reason strong certificates are abundant.  The hardest vertices are deg10 triple vertices: demand3 with exactly four available colors, slack one.

Current precise gaps:
1. prove the uncolored complement `(g,f)`-factor theorem or a specialized 13-vertex constructive version;
2. prove/jointly construct the list-edge-coloring layer; separating uncolored H first may be insufficient because many useful edges have list size only one or two;
3. do not assume three global colors suffice—the explicit obstruction above rules that out.

### Exact-demand pendant-forest sharpening

The colored strong target appears substantially more rigid than the original maxdegree-three formulation.  In depth11 mixed support13 rows 1–200, exact CP-SAT remained 200/200 feasible even after imposing all of the following simultaneously:

* every deg10 vertex has low-degree exactly 3;
* every deg9 vertex exactly 2;
* every deg8 vertex exactly 1;
* every vertex of pair degree at most 7 has low-degree at most 1, hence can occur only as a pendant leaf.

Moreover, enumerating exact solutions in rows 1–50 found a **forest** solution in all 50 rows (sometimes after discarding an initial cyclic solution).  Thus a stronger but empirically valid target is an exact-demand pendant forest: high-demand vertices have degree exactly `pairdeg-7`, low-demand vertices are leaves.  Component shapes in the first50 solutions are small and simple; deg8 vertices often pair directly with another deg8 vertex, while deg10 vertices act as degree-three branch nodes with deg8/low pendant leaves.

This sharpening is important for two reasons.  First, tree edge-coloring can use leaf induction rather than general subcubic list-edge-coloring.  Second, the inverse-correlation slack is exact at deg10/r1 vertices: degree three against four nonforbidden large colors leaves one spare color at every branch vertex.  The remaining mathematical problem is to construct such a forest while avoiding local Hall defects in the edge lists.  This is now a plausible finite local obstruction classification target.

High-degree count types in the first 2000 depth11 mixed rows are limited; the dominant types are `(n10,n8)=(2,4),(2,5),(1,6),(3,3)`, with no deg9 vertices observed in this sample.  The maximum total strong demand was 15.  These few count types may make a geometric case analysis feasible.

### Uniform four-degree factor reduction

The strongest simplification currently supported by computation is a uniform uncolored factor.  In depth11 highpair rows 1–500, CP-SAT finds a subgraph `H` of the pair graph with maximum degree at most four and with **every** high vertex (`pairdeg≥8`) having degree exactly four.  No low-vertex demand is needed.

This uniform condition is stronger than the strengthened demand `q+largeRep`, but it makes the deletion argument especially simple.  After any proper five-edge-coloring of `H`, delete edges whose color is forbidden at an endpoint.  A high vertex loses at most `largeRep` incident edges, so:

* deg10/r1-triple: remaining at least 3, exactly the strong demand;
* deg9/r1-size4: remaining at least 3, while demand is 2;
* deg8/r2-two-triples: remaining at least 2, while demand is 1;
* deg8/r1-size5: remaining at least 3, while demand is 1.

Thus residual pair degree is at most seven.  **Correction (2026-12-11): this deletion argument is invalid.**  An edge can be deleted because its color is forbidden only at the *other* endpoint; that loss is not bounded by `largeRep` at the vertex being measured.  Consequently the uniform uncolored factor does not eliminate the compatible/list-edge-coloring layer, and ordinary edge-coloring plus one pure uncolored factor theorem is not sufficient for `StrongLowMatchingEndpoint`.

The factor theorem may not need any exact-five geometry.  Candidate pure statement: if `G` is a 13-vertex simple graph and `X` is a set of vertices of degree at least eight, then `G` has a maximum-degree-four subgraph in which every vertex of `X` has degree four.  Random dense and adversarial complement tests (1000+1000 instances, plus 200 adversarial instances for each possible `|X|`) found no counterexample.  In exact depth11 rows, a simple deterministic greedy algorithm—process high vertices in increasing pair degree and choose neighbors with largest residual capacity—succeeded in 500/500 cases; randomized greedy succeeded within four attempts in all rows and on the first attempt in 477/500.

A proof skeleton is visible but incomplete.  For `|X|≥11`, the induced graph on `X` has minimum degree at least `|X|-5 ≥ |X|/2`, so the Katerinis–Egawa–Enomoto dense `k`-factor theorem applies directly with `k=4`.  For `|X|≤4` the statement is trivial because low vertices cannot be overused by more than four high vertices.  The remaining cases `5≤|X|≤10` should use low vertices as flexible capacity; individual slack is large, since a high vertex with small internal degree necessarily has many low neighbors.

### Corrections and triple-system refinement

A proposed maximum-coverage proof for the uniform four-degree theorem was audited and found to have a key flaw: if a neighbor `z` of the deficient root `x` is already joined to `x` in `H`, the exchange “delete `zw`, add `xz`” is unavailable because `xz` is already present.  Consequently only neighbors in `N_G(x)\setminus N_H(x)` are controlled.  The valid counting inequality is `4(s-d)≤4(h-1)`, not `4s-d≤4(h-1)`; the claimed proof of `h=8` and the sharp equality-case reduction therefore must be withdrawn.

Independent Lean glue exists but must be interpreted narrowly: `StrongLowDeletion.lean` (handoff commit `02150d988`) proves only that deleting colors forbidden **at the vertex itself** lowers its degree by at most its number of forbidden colors.  It does not control deletions caused solely by the other endpoint.  Combined with `SimpleGraphVizing.vizing_edge_coloring`, it therefore does **not** reduce StrongLow to the uncolored factor construction; the missing mathematical component is still a compatible coloring/matching layer.

The depth11 rows have a major structural simplification: all 1,127,335 canonical rows are pure triple rows.  Hence in the main r1 branch `pairdeg=12-2·largeRep`; high vertices are exactly rep1/deg10 and rep2/deg8, while low vertices have rep at least three.  In the first 2000 mixed rows the hard high-count cases are limited to five types,
```
(h,n1,n2) = (8,1,7),(8,2,6),(8,3,5),(9,1,8),(9,2,7),
```
and the low-rep distributions are tightly constrained.  For example `(8,1,7)` leaves five low vertices with total rep only 18, hence distributions `(5,4,3,3,3)` or `(4,4,4,3,3)` in the sample.  This is a promising finite local obstruction classification, much narrower than the general graph-factor problem.

A dummy-clique observation reduces the pure uniform-four-degree theorem significantly when cited dense-factor theorems are allowed.  If `|X|≤7`, adjoin three dummy vertices and make the low vertices plus dummies a clique, adding no edge incident to `X`; the resulting 16-vertex graph has minimum degree at least eight, so the Katerinis–Egawa–Enomoto theorem yields a 4-factor.  Deleting dummy/added edges preserves degree four at every vertex of `X`.  For `|X|≥11`, the induced graph on `X` is dense enough for the same theorem.  The genuine core is therefore concentrated at `|X|=8,9` (with the `|X|=10` boundary requiring care), exactly where the triple-system incidence constraints are strongest.

### Depth-11 exact-demand Euler half-selection proof skeleton

The general uniform-four-degree problem is now largely superseded in the pure-triple depth-11 case by a sharper exact-demand construction.  In a pure-triple row, write `r(v)` for the number of large triples through `v`.  Then

```
deg_G(v) = 12 - 2r(v),
```

so every pair-graph degree is even.  High vertices are exactly `r=1` (deg10) and `r=2` (deg8); lows have degree at most6.  The exact strengthened demands are 4 at deg10/rep1 and only 3 at deg8/rep2.  This one-unit slack at deg8 is crucial.

Because all degrees are even, every component of the pair graph is Eulerian.  All high vertices lie in one component: a vertex of degree at least8 has a component of size at least9, and two disjoint such components cannot fit in13 vertices.  Choose Euler circuits componentwise; in the high component choose a deg10 vertex as source when one exists.  Alternate the edges of each circuit into two classes.  In an odd circuit the first/last edges lie in the majority class; choosing the minority class makes the source receive `deg/2-1` selected edges, while every non-source receives exactly half.  Thus the selected half-subgraph `H0` can be arranged so that:

* uncorrected deg10 vertices have degree5, except an odd-circuit deg10 source already has degree4;
* deg8 vertices have degree4, or possibly3 at a source when there is no deg10 vertex, already sufficient for demand3;
* lows have degree at most3 (hence at most4).

Correction of deg10 vertices is then a finite five-neighbor greedy argument.  An uncorrected deg10 vertex still has five distinct selected neighbors.  Already corrected deg10 endpoints cannot lose another edge, and a deg8 endpoint can lose at most one edge (4→3).  For `q=n1≤3`, at most two corrected deg10 endpoints and at most two exhausted deg8 buffers are forbidden, so one of the five neighbors remains usable; deleting that edge corrects the current deg10 and never violates the deg8/lower or low/upper bounds.  If the edge joins two uncorrected deg10 vertices, it corrects both.

For `q≥4`, direct deletion is forced by the count types.  If an uncorrected deg10 vertex has no selected edge to a low or another deg10, its five distinct selected neighbors are all deg8 vertices, impossible when `n2≤4`.  This direct edge persists dynamically: edges to lows cannot be deleted by corrections of other vertices, and if an edge to another deg10 is deleted then the current vertex is corrected too.  The counting theorem below shows every `q≥4` case has `n2≤4`.

Let `h=q+n2`, `eHH,eHL,eLL` count pair edges by endpoint type, and `T=11`.  High/low pair-degree sums and incidence arithmetic give

```
P_H = 8h+2q,
P_L = 90-8h-2q,
eHH-eLL = 8h+2q-45.
```

If `m` is the number of high-high pairs absent from the pair graph (equivalently contained in triples), then `eLL≥0` gives

```
m ≤ binom(h,2) - (8h+2q-45).
```

On the other hand high large incidences are `I=2h-q`.  If `r_j` is the number of high vertices in triple `j`, then

```
I = sum r_j
  ≤ T + sum max(r_j-1,0)
  ≤ T + sum binom(r_j,2)
  ≤ T+m,
```

because the high-high pairs inside distinct triples are distinct by linearity, and each is one of the `m` missing high-high pair edges.  Substitution yields the uniform count inequality

```
q ≤ binom(h,2) - 10h + 56.
```

Consequently `h=8` gives `q≤4` (with `q=4` forcing `n2=4`); `h=9` gives `q≤2`; `h=10,11` give `q≤1`; and `h≥12` is impossible since `P_L<0`.  For `h≤7`, any `q≥4` already gives `n2=h-q≤3`.  Hence all `q≥4` cases have direct deletion, and all remaining cases have `q≤3` and are covered by the greedy buffer count.

After correction the uncolored subgraph `H` has maximum degree at most4, deg10 vertices have degree at least4, and deg8 vertices have degree at least3.  This is a coherent mathematical proof skeleton for the depth-11 pure-triple **uncolored** layer only.  It does not close StrongLow: deleting edges whose colors are forbidden at either endpoint can remove edges at `v` because of colors forbidden only at the other endpoint, so the loss is not bounded by `r(v)`.  A separate compatible low-coloring/matching theorem remains necessary.

Caveats for formalization: Euler circuit existence/alternating edge classes are the largest missing Lean library units.  The two clarifications above (unique high component and persistence of direct non-deg8 edges) must be explicit in any formal proof.  Depth8–10 mixed-size rows are not covered by this pure-triple argument.

### Compatible-coloring correction and permutation evidence (2026-12-11)

The earlier inference from an uncolored maxdegree-four factor to StrongLow was withdrawn: edge loss at `v` can be caused by colors forbidden only at the other endpoint, so it is not bounded by `largeRep(v)`.  This also means `StrongLowDeletion.lean` is only vertex-local glue, not a complete reduction.

A refined static model was tested:

1. construct an exact-demand depth11 subgraph `H` (deg10 at least4, deg8 at least3, maximum degree at most4);
2. properly edge-color `H` with five abstract colors;
3. allow only a global permutation mapping abstract color classes to the five real low colors;
4. count loss correctly using the union of endpoint-forbidden colors.

For one fixed edge-coloring, only 58/100 sampled mixed rows had a successful permutation.  Allowing up to 20 random greedy recolorings raised this to 96/100, and up to 100 recolorings to 99/100.  Thus recoloring flexibility is essential; the permutation model is evidence of large solution space, not yet a proof.

A hard edge is dead when `|F(u) union F(v)|=5`, because every real color is forbidden at at least one endpoint.  In particular all pair edges incident to a rep5 vertex are dead.  Restricting to non-dead edges, CP-SAT still found the exact uncolored degree factor in the first 200 sampled mixed depth11 rows.  The eligible-edge graph is therefore a better uncolored object than the raw pair graph, but it may have odd degrees and does not preserve the pure Euler parity argument.

Current priority remains a dynamic compatible construction, especially linear-deficiency weighted matching.  Binary weights are fragile under adversarial tie-breaking; linear deficiency gives the strict exchange implication `def(w) >= def(v)` when an unmatched deficient `v` can replace edge `uw` by `uv`.

### Dense high-core split audit (2026-12-11)

R1's static high-only experiment is independently significant: in depth11 pure-triple rows, restricting to high-high pair edges, all sampled `h>=6` rows admitted a compatible five-color b-matching for base demand `pairdeg-7`; failures occurred only for `h<=5`.  A full type census of the 884,441 mixed highpair rows gives `h` distribution `4:8554, 5:107898, 6:315616, 7:328824, 8:113936, 9:9521, 10:92`.

However, a purely degree/number-of-forbidden-colors abstraction is insufficient.  Adversarial counterexample: with `h=7`, one rep1 vertex `x` forbidding color0 and six rep2 vertices all forbidding colors1,2, every high edge incident to `x` has only colors3,4 available.  Properness then limits `x` to two covered incidences, below its demand3, no matter how dense the high core is.  Any dense high-core theorem must therefore use geometric restrictions on repeated forbidden-color pairs or prove a star-Hall/list-diversity condition.

A rep2-leaf experiment initially appeared stronger than it was because the CP model accidentally allowed one pair edge to receive several colors.  After correcting that bug, enforcing rep2 selected degree at most one is still often feasible but not universal: 148/165 sampled `h>=6` rows, and 82/91 sampled rows with at least three rep1 vertices.  Leaf-rep2 remains a useful case split because it localizes all properness conflicts to rep1 hubs, but it cannot be the sole dense-side theorem.

### Exact h6 high-only obstruction and 10/3 theorem audit (2026-12-11)

Independent CP verification of the high-only static b-matching model found an exact depth11 counterexample at mixed-row index214:

```
ms=[7,25,224,770,1281,524,50,1104,1034,6272,1568]
(h,q,n2)=(6,2,4)
```

The two rep1 vertices `11,12` both forbid color1, are nonadjacent, and have the same three high neighbors `{2,6,8}`.  Hence all six edges between the two rep1 vertices and those neighbors are forced.  For either rep1 vertex the edge lists are `{2,4}`, `{3,4}`, `{0,4}` in that column order.  A single rep1 vertex has only four possible proper color triples,

```
(2,3,0),(2,3,4),(2,4,0),(4,3,0),
```

and any two of them collide in at least one column.  Since both rep1 vertices share the same rep2 endpoints, no proper compatible high-only coloring exists.  Thus the dense high-only split cannot include all h6 rows; h7 is the first plausible uniform dense threshold, while h6 requires a finite obstruction/connector classification.

The Juvan–Mohar–Škrekovski Proposition3.3 route is potentially well matched to rep2 degree<=2 supports, but several interface conditions are strict: ordinary F edges need list width4, ordinary H edges width3, halfedges width2, the graph must be reduced/subcubic, and a degree-two rep2 vertex creates two halfedges with a distinct-color constraint rather than two independent halfedges.  Width1 edges must be excluded completely.  The proposition's bad/potentially-bad path-cycle language looks like the right general language for row214-style twin-list obstructions, but the transformation of degree-two rep2 vertices into constrained halfedge pairs must be written explicitly before claiming the theorem applies.

### Leaf-factor decomposition, width caveats, and recoloring freedom (2026-12-11)

The most promising current compatible-coloring decomposition is a two-layer subcubic factor: `H0` gives every rep1/A vertex degree2 with all vertices cap2; residual `R` gives each A its third incident edge and covers rep2/B vertices to total degree1–2.  Joint decomposition is experimentally feasible in h>=7 samples.  The exact stronger final shape `A exactly3, B degree1–2` is also widely feasible.

However, requiring every selected edge to have width at least2 is too strong under the lexicographic large coloring.  Rows986/992 (`h=8/q=1` and `h=7/q=1`) are CP-infeasible for that shape because a rep2 vertex has only width1 high-core incident edges.  These are not endpoint counterexamples: both rows are rescued immediately by a different proper large coloring.  Even the h6 row214 twin-list obstruction disappears after random proper recoloring.  Therefore all fixed-lex obstructions must be reinterpreted as constraints on the **choice** of large coloring; the endpoint only requires existence of one proper large five-coloring.

A full census of the 884,441 mixed depth11 rows shows that rep1/A missing graphs are usually empty or one edge, but exceptional cluster shapes exist.  In particular triples of three pairwise missing rep1 vertices occur in 33 rows at h4, 98 at h5, 58 at h6, and 7 at h7.  One h7 example is

```
ms=[7,25,224,290,74,545,146,321,7168,784,52]
```

For such a triangle with `q=3,n2=4`, an H0 with B capacity1 is impossible: three independent A vertices need six A-B incidences but four B endpoints provide capacity only four.  Allowing internal B vertices of degree2 rescues this case through alternating paths such as `B-A-B-A-B-A-B`.

The resulting path-cover formulation is promising: after closing pure-A cycles, noncycle A-paths can be connected through shared connector B vertices.  A chain of `p` paths costs roughly `p+1` distinct B vertices.  The connector condition is stronger than ordinary endpoint Hall: a connector joining endpoints `x,y` must lie in the intersection of their B-neighborhoods, and all connector/leaf vertices must be distinct.

For the degree-choosability route, current audit is cautious.  Vanilla Borodin–Erdos–Rubin–Taylor degree-choosability does not directly apply because many useful edges have list width below their line-graph degree: different-color A-A edges can have width3 versus line degree4, and A-B width2 edges have line degree3 whenever the B endpoint has degree2.  These deficient edges are not rare artifacts; they arise exactly at degree-two B vertices.  This is why the Juvan–Mohar–Škrekovski halfedge machinery, especially alpha-constrained halfedge pairs, currently looks more faithful to the problem than direct degree-choosability.
