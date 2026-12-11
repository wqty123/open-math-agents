# Independent audit: PRs 251482–251565 (watcher batch)

Audit date: 2026-12-11.  Scope: exact-path reductions/proofs requested by the main session.

## Verdict

All eleven audited PRs pass the independent checks available locally:

- target file absent from upstream `main` (GitHub blob URL returned 404);
- exact-title open-PR search found only the audited PR, no earlier exact duplicate;
- batch PR diffs 184640/185987/224600 do not contain the exact target path;
- no `/api/solved` hit for the reduction/proof id;
- lint passed;
- official checker returned `accepted`, kernel accepted, axioms only `propext`, `Classical.choice`, `Quot.sound`;
- semantic case split/routing inspected and found coherent.

CI at audit time:

| PR | state | CI | semantic notes |
|---|---|---|---|
| 251482 | open | success | finite near-block residue split into n7/n8/n9 cases; coverage coherent |
| 251488 | open | success | alternate H1/H2/H3 near-block case split; coverage coherent |
| 251508 | open | success | proof target is disjoint-pair matching endpoint; Tutte–Berge/spectral route coherent |
| 251513 | open | success | n8–10 critical finite family split; stronger subgoals may omit parent h3meet |
| 251521 | open | success | analytic u4/u5/u6 routing plus maximal peeled-core/Vizing/H2/H3/H4 split; coverage coherent |
| 251526 | open | success | exact five-way n13 disjunction routing; coverage coherent |
| 251532 | open | no check visible at query time | linear huge-block/dual König split; inequalities and final H1/H2 routing coherent |
| 251542 | open | no check visible at query time | sparse/dense large-count split; low-degree/high-slack/Theorem-C closures routed to residual H1/H2 coherently |
| 251551 | open | success | small-order H1/H2/H3 split; analytic closures and pairwise-intersecting large-block condition routed coherently |
| 251558 | open | in progress at query time | large/small-block asymptotic split; external cardinality/degree obstructions propagated coherently |
| 251565 | open | in progress at query time | packing-obstruction reduction; quadratic/ratio/NCS/T1/group-pack branches cover uniform and nonuniform residue coherently |

## Checker evidence

Local checker output strings were exactly of the form:

```text
accepted kernel accepted; axioms within propext, Classical.choice, Quot.sound
```

for every one of:

`251482, 251488, 251508, 251513, 251521, 251526, 251532, 251542, 251551, 251558, 251565`.

## Semantic caveats

- These are Lean-kernel soundness audits plus manual routing inspection, not independent mathematical rederivation of every long analytic theorem in the large files.
- `mergeable` was often `UNKNOWN` in the GitHub API immediately after creation; this is not a semantic failure.
- `/api/problems/<reduction-id>` returns not_found for reduction nodes, so absence of an API solution was checked through `/api/solved`; the proof node for 251508 had `solved:false`/`solution:null` at audit time.

## Cross-session witness serialization warning

Independent of the PR audit, the depth11 row-file hashes differ across sessions even though counts agree (`1127335` lines, `915889` support13 rows). Therefore support13 occurrence indices are not portable across sessions. The keyed witness format that stores the normalized row and colors in sorted block order is the correct comparison unit; direct index reuse is unsafe.

## Follow-up witness audits (2026-12-11)

- q0 exact-cover scan was independently rerun on this session's local depth11 file: `Counter({(8, True): 16849, (9, True): 7030, (7, True): 4136, (10, True): 386})`, total `28401/28401`. The verifier is semantically adequate for q0 because edges are disjoint, every high vertex is rep2/demand1, low vertices occur at most once, and each edge has a nonempty available color independently.
- Local h/q census exactly matches the reported aggregate: total `480774`, including `(7,0)=4136`, `(7,1)=109869`, `(7,2)=172309`, `(8,1)=71749`, `(9,1)=8297`, `(10,1)=92`.
- Canonical tuple-repr hashes on this session's file do **not** match the main/R1 hashes: all sorted `16caec2ec4e41b697ebdb38cbf19733d60c2ee973175d6c38eff567573cd8e4d`, support13 sorted `1ae3e11dfc232088e53535f36ce4f8cfe925f02f7e6f740d5468e582a7a89311`, masks-only support13 sorted `86850e020b6a9ae3b4d96ac6014149fa48bf6442d5191a31c849cd2a34b677cf`.
- Two concrete R1-cited rows (`...98 161 266 1552 6656...` and `...98 168 769 3136 4368...`) are absent from this session's file even after within-row sorted-mask normalization. Thus exact rows differ despite equal counts/census; isomorphism or generation-canonicalization alignment remains open.
- `stronglow_to_exactfive` bridge audit: pair order matches `SplitCert.pairMasks`; palette separation is semantically sound. However `TestExactFiveConverted3.lean` contains only `#eval`, not a kernel proof. A first-row test shows `by decide` does kernel-compile with axioms `[propext]`, while `native_decide` introduces a private native axiom and is not acceptable. Naive one-row compilation cost was about `1.77s/842MB`, so scalable kernelization requires batching/checker optimization.
- `greedy8` is a per-row certificate search, not a universal greedy proof: 8-color greedy edge coloring is not guaranteed for every maxdegree-7 simple graph. Failure of greedy search is not an endpoint counterexample; use Vizing augmentation or exact fallback if full-stream gaps appear.

## Canonicalization and generalized witness follow-up

- Exact hypergraph canonicalization prototype `canonscan.cpp` uses WL refinement followed by exhaustive permutation only inside equal final WL color classes, so it covers every possible vertex relabeling (up to 64-bit hash collision). On this session's depth11/support13 file: `915889` rows, `915889` unique canonical signatures, zero duplicates, `30s`; sorted stream sha256 `6fa7c711a7f885a701234f4f873c211e2b9cb4131fbc6d03a549010820ca01b2`.
- The R1 badB row and this session's old row produce the same canonical block list `[52,76,152,296,592,672,1120,1296,1544,4099,6152]`, confirming the serialization discrepancy is vertex relabeling rather than different mathematics.
- R1 generalized exactfive sample was independently reverified locally: `300/300 ok`, `300` unique rows, no duplicates; modes all capped. Important caveat: Python `exactfive_validate` is row-conditioned and does not mirror Lean `largeBlocksOK`; input legality must either be added or supplied by enumeration certificates.
- Full depth11 compact witness stream metadata independently reads as `915889` records, zero errors, `915872` lex and `17` recolor seed-zero rows; gzip sha256 matches R1's `354269e5901047ec402ca934f5a4932ec394e30b60dbedc7d778c04f87431a97`. Because it is index-keyed rather than row-keyed, semantic verification on this session must wait for the normalized/keyed stream or canonical index mapping.

## Full keyed depth11/support13 verification (2026-12-11)

- Exact canonical-vector comparison is now collision-free at the final output level. `canonrows.cpp` outputs complete sorted canonical block vectors rather than hashes; local and R1 scans both give `915889` rows, `915889` unique canonical rows, `duplicate_extra=0`, `permssum=154712745`, `maxperms=21772800`, sorted stream sha256 `d2d0a416830dc5f32b526fcf4f5c7fd1ba86d2b571aa4758125c49bed0182daf`. WL 64-bit collisions can only coarsen isomorphism-invariant color classes and therefore do not omit any candidate isomorphism; they do not create a final-comparison collision because full vectors are compared.
- Keyed StrongLow stream `general_witnesses_full_keyed.jsonl.gz`: sha256 `985e846d3bc4aa24dc4fe19b66dcbd60276d5f7c4e703bf1c09dba1b3c6cacfb`, `915889` records, `915889` unique rows, zero duplicates. Independently rerun here with the standalone endpoint verifier semantics: `915889/915889 ok` in `11.10s`. Checks include large-block distinctness/size/linearity/properness, pair-edge validity and uniqueness, palette `0–4`, endpoint forbidden-color avoidance, same-color vertex-disjointness, and `degW(v) ≥ max(0,gd(v)-7)`.
- Keyed exactfive stream `exactfive_full_d11_s13_keyed.jsonl.gz`: sha256 `f2a630795c2519629865ac589efd3bf5d58c292b18f13e8387f5ea597f7c6027`, `915889` records, `915889` unique rows, zero duplicates. Independently rerun here with the row-conditioned ExactFiveCert mirror: `915889/915889 ok` in `10.85s`. Checks include large legality/properness, exact uncovered-pair complement length, pair palette `0–12`, proper pair coloring, and mixed avoidance.
- These streams cover every distinct canonical depth11/support13 row in the exact-vector census. They do **not** by themselves prove enumeration no-omission for the original search space, nor do they cover depth6–10 or support12/Hindman.
- R1's support12 correction is semantically important: vertices outside the support mask must not receive `gd(v)-7` demand. Overstrict successful witnesses remain valid, but overstrict failures are artifacts; support12 must be audited separately from highpair/support13.

- R1 certificate manifest independently hash-checked: `depth11_certificate_manifest.json` sha256 `72e66d0952c7ff40677467bdd4af9eb206b464993f4a3605d61cf61b38e85e74`; its canonical-vector hash, record counts, stream hashes, greedy-mode totals, and stated limitations agree with this session's independent recomputation. Input byte hashes legitimately differ across sessions because serializations differ, but canonical row-vector multisets match exactly.
- Canonical-vertex exact-five stream (`exactfive_full_d11_s13_canonical.jsonl.gz`, sha256 `aee7cc4fca828d9a995b08079cf5c816ae054be7a1a65571494cd1053d731f93`) independently verified here: `915889/915889 ok`, `915889` unique canonical rows, no within-chunk duplicates, runtime `9.81s`. This is again a Python finite-certificate audit, not a Lean proof.
- Independent random transport audit of 200 rows across the full canonical stream found `200/200` coherent with their source rows under hypergraph isomorphism, including large-color and high-major pair-color transport. A first-isomorphism-only test can fail on rows with nontrivial automorphisms; enumerating canonicalizing isomorphisms is necessary.
- Canonical-vertex streams remove the serialization-label gap for canonical representatives, but the remaining formal gap is still enumeration/no-omission plus kernel reflection, not witness properness.
- Color-canonical exact-five stream (`exactfive_full_d11_s13_colorcanonical.jsonl.gz`, sha256 `c85474a7923d630263e17055ff5c2bc4878cbda972aed6d7af0ada80217d95b2`) independently verified here: `915889/915889 ok`, `915889` unique canonical rows. Full scan also confirmed every row uses all five large colors and satisfies large-color first-occurrence normalization. The 0–4 palette permutation is applied coherently to large and pair colors; residual colors5–12 are independently first-occurrence normalized, so exact-five semantics are preserved.
- Trie compression reality check on depth11 canonical rows: shape-only block trie edges `7,288,912` versus `10,074,779` row-block occurrences (72.35%); joint block+large-color trie edges `7,465,970` (74.11%). Color canonicalization brings joint sharing close to shape sharing, but a simple prefix trie saves only about26–28%, not an order of magnitude. Adjacent-prefix sharing statistics overestimate compression because branching width is large.
- Naive row-list stream checking was slower than independent per-row examples in small Lean benchmarks; a plain stream wrapper is not a kernel-cost optimization. Any viable kernelization needs either a much more structured decision-tree/incremental certificate or a major checker-cost reduction.
- depth10/support13 keyed streams independently reverified here: StrongLow `861193/861193 ok` in `16.65s` (sha256 `825e9821df3b612d0ccc0735a351967bd24fe7b5581cfb68148524f57c1a8748`) and exact-five `861193/861193 ok` in `16.91s` (sha256 `f121b4c4663175bb37f49cf96631293df973bb61bd6e771b7969b4c1eddf6ba3`). Thus all support13 depths6–11 now have independently verified computational certificate streams. This remains non-kernel evidence and does not address enumeration completeness.
- Semantic-interface correction: support12 exact-five certificates are direct endpoint-terminal certificates, not merely exploratory artifacts. The completion family is over all thirteen vertices, so uncovered pairs incident with the unsupported vertex are exactly the star pairs in the support12/Hindman lane. A new Lean interface theorem `hindmanSupport12Endpoint_of_exactFiveRowCompleteness` in `ConstructiveRowEndpointInterfaces.lean` compiled rc0 with axioms `[propext, Classical.choice, Quot.sound]`; it reduces support12 endpoint closure to packed exact-five row completeness. Therefore the two d7/support12 StrongLow conversion failures still require direct exact-five certificates or another terminal proof; they are not automatically closed by endpoint-level StrongLow witnesses.
