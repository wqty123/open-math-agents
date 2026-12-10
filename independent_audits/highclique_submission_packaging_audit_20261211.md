# Highclique endpoint and submission-packaging audit (2026-12-11)

Scope: semantic audit of `E19m/HighcliqueEndpointAdapter.lean` and the terminal-enumeration chain, plus a submission-oriented packaging assessment.  This is not another full rebuild; main session already reported 1209/1209 modules zero-fail.

## Verdicts

1. **Endpoint shape: exact.**
   `HighcliqueEndpointAdapter.lean` sha256 `21c7913aa8f0104e1a8edcf1ba78a30500c28290f8a140e43842d0c228274822` defines `HighcliqueExactSupport13Endpoint` with exactly the same normalized binder order, hypotheses, and conclusion as `FiniteH4SupportSplitIntegration.HighcliqueExactSupport13Endpoint`:
   `T L C`, six-core cardinal/subset hypotheses, global size/linearity, large-block size 3..5, correct choose-cost `choose 2 - 1 ≤ 23`, exact support equality, `T = 13`, core linearity/pairwise intersection, then subtype proper coloring.  No semantic weakening found.
   The support-13 adapter theorem is the original T-general theorem instantiated through `T = 13 → 12 ≤ T`, as expected.

2. **Terminal enumeration completeness: semantically strong.**
   `TerminalEnumerationComplete T terminalStates` quantifies over *every* abstract feasible anchored state whose support has exact cardinal `T`, and returns an index `j` plus a vertex permutation `e` with exact family equality
   `terminalStates j = state.image (map e)`.
   This is genuine no-omission up to vertex permutation, not merely a lower-bound or one-sided inclusion.

3. **Terminal coloring certificates: semantically strong enough for the endpoint.**
   `TerminalCertificateColoring F` colors both blocks in `F` and every pair edge linearly eligible against `F`.  `coverProperColoring_of_terminalCertificate` proves every ambient cover block is eligible: size-2 blocks are pair edges linear against large blocks, and larger blocks are in the filtered large family.  Thus the terminal row certificate is not merely a large-block coloring; it does imply the endpoint subtype proper coloring.

4. **No hidden core omissions found.**
   At support 12 the tagged union omits core index 13, but the code replaces that branch by `impossible_of_core_support_gt` (`support 13 > target 12`).  At support 13 it omits core indices 3 and 10, replaced by cost/support contradiction lemmas.  The other cores dispatch to their generated coverage theorems.  Since the split is by `fin_cases ci` over all `Fin 15`, these exclusions are explicit mathematical impossibility cases, not silent omissions.

5. **Catalog completeness chain is also strong.**
   `CatalogTerminalComplete` itself states exact-support coverage of every feasible family containing the core image.  It is derived from saturation through `reach_large_family_exact_target`, whose conclusion is exact equality with the whole family `H`, not a subfamily.  The terminal-node filtering then only selects rows whose support-bit count equals the target, using exact support preservation under permutation.

## Packaging constraints

* One OMA submission is one file.  Proof files may import the target statement/reduction module and Mathlib only; they cannot import other proof artifacts.
* Merged reduction files can act as shared infrastructure for downstream proofs, so splitting must happen through actual reduction nodes and their hypotheses.  It cannot be done merely by splitting Lean modules locally.
* Default proof cap is 512 KiB.  `tools/large_proofs.txt` can raise a specific proof cap only up to 4096 KiB, after owner approval/evidence that the smallest form needs it.
* The endpoint dependency closure currently has 922 modules, about **12.12 MiB** of Lean source: **11.65 MiB** core-specific certificate/data modules plus **0.48 MiB** generic infrastructure.  Even the maximum large-proof cap cannot accommodate a direct textual monolith.
* xz entropy of all highclique sources is only about 1.9 MiB, and the heavy core/target groups are highly repetitive.  This suggests dense bitstream/procedural encodings can compress source substantially, but xz size is only a lower-bound heuristic, not a Lean-source guarantee.

## Size profile of certificate groups

Approximate source sizes including `Cert*`, `Term*`, `Integrated*`, and `TerminalCert*` modules; xz column is a compressibility heuristic.

| group | files | Lean source | xz heuristic |
|---|---:|---:|---:|
| C0T12 | 124 | 2009 KiB | 277 KiB |
| C0T13 | 178 | 3624 KiB | 480 KiB |
| C9T12 | 114 | 1766 KiB | 254 KiB |
| C9T13 | 127 | 2242 KiB | 337 KiB |
| C13T13 | 373 | 3565 KiB | 387 KiB |
| all other core/target pairs | 242 | about 720 KiB total | mostly 4–11 KiB each |
| generic dependency infrastructure | 54 files overall | about 495 KiB | — |

The heavy lanes are exactly core0, core9, and core13; all other core/target pairs are small.

## Concrete packaging gaps

1. **No direct monolithic submission route.** 12.12 MiB dependency closure exceeds even the exceptional 4096 KiB cap.
2. **Dense certificate representation is not yet built.** Current certificate source is textual/nested and heavily duplicated.  A submission artifact needs node-indexed natural limbs/bitstreams and procedural `at` lookup, not nested list syntax.
3. **Kernel runtime is still a separate bottleneck.** Even if source size fits, broad `by decide`/scan terms may explode.  Chunks need nat-indexed scan composition with small kernel-decidable leaves, following the current chunked artifact pattern but flattened into one file.
4. **Reduction-tree placement is unresolved.** Since proofs cannot import proofs, the grouped endpoints or chunk-correctness facts must be introduced as hypotheses in real reduction files.  A local multi-file refactor alone has no submission effect.
5. **Heavy lane C0T13 is already near the 512 KiB entropy heuristic.** It should be split even after dense packing, unless owner approval for a larger cap is intentionally sought.

## Recommended file-level decomposition plan

Use the reduction tree as the distribution mechanism.  Do not attempt a 1209-module monolith.

1. **Endpoint parent reduction** at the exact highclique leaf:
   introduce four grouped hypotheses:
   * H1: light-core certificate aggregation (all small core/target pairs),
   * H2: core0 exact-support coverage/coloring,
   * H3: core9 exact-support coverage/coloring,
   * H4: core13 support13 coverage/coloring.

   The reduction file should carry only generic interfaces and the composition theorem from these grouped facts to the endpoint; it should not carry certificate data.

2. **Second-level support splits**:
   * H2 reduction: split into core0T12 and core0T13.
   * H3 reduction: split into core9T12 and core9T13.
   * H4 can directly represent core13T13 because support12 is impossible.
   * H1 can either be one small artifact or split support12/support13 if the combined file becomes noisy.

3. **Chunk heavy core/target lanes below the support split**:
   split each heavy lane into checker-correctness chunks, preferably by node ranges and by separating these independent data obligations:
   * saturation/catalog-trie correctness,
   * permutation-table correctness,
   * terminal-row scan correctness,
   * catalog/node row equality.
   These should be combined by small reduction files.  The leaf proof for each chunk contains only that chunk's dense data and kernel-checker theorem.

4. **Dense encoding requirements before slicing**:
   * represent catalog entries and terminal rows as packed natural limbs with deterministic bit offsets;
   * use node-indexed functions (`entryAt`, `termAt`, `permAt`) rather than long nested lists;
   * prove scan composition once generically, then instantiate chunks;
   * avoid proofs whose kernel obligation scans the full lane at once.

5. **Priority order**:
   1. generic endpoint adapter + light cores (small, easiest first submission-path validation),
   2. core13T13 (needed only support13 and self-contained),
   3. core9T12/T13,
   4. core0T12/T13 (largest and most likely to need deeper chunking).
   This matches the requested support12/13 and core0/9/13 decomposition rather than a monolith.

6. **Fallback only**: request a `large_proofs.txt` exception if dense core0T13 or a combined lane remains above 512 KiB after chunking.  This should not be the primary design, because even 4096 KiB does not solve the monolith and may create CI/runtime failure.

## Related highpair update affecting total submission scope

R1's latest census suggests the exact-five CSP certificate lane may not depend on r1/r2 or exact chromaticity at all.  The current `ExactFiveCertificateSoundness` confirms this locally: its semantic theorem uses only bounded masks/counts, proper large-five coloring, proper pair-thirteen coloring, and mixed endpoint avoidance; no r1/r2 predicate or exact-five chromatic assumption appears.  If the unified support13 scans remain universally successful on Colorable5 rows, the highpair endpoint can be one unified exactFive lane and the enlarged-Hindman r1 branch may become unnecessary.  This simplifies mathematics but greatly increases row-certificate scale, so the same dense bitstream/chunking requirements become even more important.
