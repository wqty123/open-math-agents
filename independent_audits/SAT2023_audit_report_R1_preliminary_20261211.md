# SAT2023/SMS EFL' audit report (preliminary, 2026-12-11)

## Reproduced software chain

Paper-era source: `/home/ubuntu/repos/sat-sms-2023`, commit `a442fd2` (2023-07-26).
Later v1 source used only for its already-fixed symmetry witness checker and vanilla CaDiCaL binary:
`/home/ubuntu/repos/sat-sms-v1`.

The paper-era tree builds on this VM after local cmake/ninja/Boost setup. The generated paper-era
DIMACS header is nonstandard/reversed (`p cnf <num-clauses> <next-var>`); SMS ignores the header,
but independent checkers need a corrected standard header. This was fixed in v1.

## Command reconstruction

The exact historical batch scripts for the Figure-3/Theorem-14 runs are not present in the public
GitHub history nor in the Software Heritage source directory `swh:1:dir:c50f1ce7d22717e113b915ae9976da0cb0e67c1d`.
Thus the exact historical commands cannot be recovered from public artifacts. The reconstructed
search command for bucket `(13,m)` is:

```bash
cd /home/ubuntu/repos/sat-sms-2023
PYTHONPATH=. PATH=/home/ubuntu/repos/sat-sms-2023/build/src:$PATH \
python3 encodings/efl.py --n1 13 --n2 M --selectCriticalSubgraph 14 \
  --args-SMS "--min-chromatic-index-hypergraph 14 \
    --symClauses symclauses.txt --print-added-clauses added.cnf"
```

For a proof-producing run, keep the dynamically added clauses, construct `augmented.cnf`
(initial encoding plus all propagator-added clauses, with a corrected DIMACS header), then run
ordinary CaDiCaL:

```bash
/home/ubuntu/repos/sat-sms-v1/cadical/build/cadical -q augmented.cnf proof.drat
/home/ubuntu/sat_audit/drat-trim augmented.cnf proof.drat
```

This two-pass method is the method described in the paper. The first pass does not need `--proof`;
all direct-probe runtimes below are therefore conservative because I did pass `--proof`.

The public docs do not use `--hindman`; I likewise did not use it. Whether the authors used it
for the original n=13 high-m runs is not recoverable from the public repo.

## Encoding audit notes

`--selectCriticalSubgraph 14` uses sequential-counter index `14-1-1`; because returned counter
index `k-1` means “at least k true”, this encodes minimum degree at least 13 in the selected
intersection subgraph, matching a 14-critical / `(13-1)`-reduced EFL' instance. Large hyperedges
(size at least 3) are forced to be selected, as required by the paper's reduction.

The covering constraints enforce a linear space (every vertex pair covered), linearity constraints
enforce at most one common vertex per hyperedge pair, and intersection variables are correctly
tied to existence of a shared vertex by the AND/OR gadgetry. A small satisfiable n=5,m=8 model
printed by the solver was independently checked to be a linear space.

## Critical symmetry-artifact issue and fix

Public paper-era commit `a442fd2` does **not** print the witness permutation to `--symClauses`,
despite the paper saying permutations are stored. The corresponding exception object already
contains the permutation; v1 later prints it. I backported that small output change to:

`/home/ubuntu/repos/sat-sms-2023/src/minimalityCheckCommon.cpp`

With this patch, v1's checker validates all tested paper-era clauses. I additionally checked that
every witness preserves the bipartition: vertices `0..12` map within themselves and hyperedge
vertices `13..12+m` map within themselves.

## Small-case reproduction

Patched paper-era n=8,m=14:

- artifacts: `/home/ubuntu/sat_audit2023/n8m14_wit/`
- initial CNF: 16,468 clauses, 4,186 variables
- dynamic clauses: 387 = 385 symmetry + 2 coloring
- search time: 0.44 s
- all 385 symmetry clauses pass v1 witness checking; all preserve the bipartition
- both coloring clauses pass independent structural validation
- direct propagator DRAT happened to verify in this small case, but this does not scale (below)

## Full n=13,m=66 end-to-end reproduction

Artifacts:

- first pass: `/home/ubuntu/sat_audit2023/n13m66_full/`
- two-pass proof: `/home/ubuntu/sat_audit2023/n13m66_twopass/`
- validator: `/home/ubuntu/sat_audit2023/validate_bucket.py`

Results:

- initial formula: 568,970 clauses, 109,605 variables
- dynamic clauses: 11,007 = 10,750 symmetry + 257 coloring
- first-pass search time: 50.22 s, max RSS about 177 MB
- symmetry witness validation: 10,750/10,750 pass; bipartition bad 0
- coloring structural validation: 257/257 pass
- exact conversion/cross-check: every non-coloring dynamic clause matches the corresponding
  signed-edge symmetry clause after the standard complete-graph edge-variable ordering;
  `symconvbad=0`
- ordinary CaDiCaL second pass: UNSAT in 3.77 s, RSS about 140 MB
- two-pass DRAT proof size: 19 MB
- `drat-trim`: `s VERIFIED`, verification 8.96 s
- proof sha256: `cfde9390eaffdc33b3bb04ee5a022228a8449ed63eb5c7214eaf24f8848dc3a9`

This is a complete end-to-end independently checkable certificate for one target bucket, modulo
the separate encoding/correctness audit and the mathematical reduction audit.

## Important direct-DRAT failure

Direct propagator proof logging is **not reliable** even in v1:

- paper-era n13,m66 direct `proof.drat`: `s NOT VERIFIED`
- v1 n13,m66 direct `proof.drat`: `s NOT VERIFIED`

Failure occurs late in backward checking (`RAT check failed`), with deletion warnings. This is
consistent with the paper's warning that direct proof production in the modified CaDiCaL is
experimental. It is not evidence of unsound search, but direct `.drat` files from SMS should not
be used as certificates. Use the two-pass augmented-formula proof instead.

## Additional completed buckets

All used the patched paper-era tree.

| bucket | SMS search | dynamic clauses | two-pass CaDiCaL | proof size | DRAT check |
|---|---:|---:|---:|---:|---|
| n13,m64 | 107.59 s | 13,292 = 11,835 sym + 1,457 color | 8.96 s | 68 MB | `s VERIFIED` |
| n13,m65 | 45.02 s | 10,091 = 9,917 sym + 174 color | 5.66 s | 26 MB | `s VERIFIED` |
| n13,m66 | 50.22 s | 11,007 = 10,750 sym + 257 color | 3.77 s | 19 MB | `s VERIFIED` |

m64/m65 artifact paths are `/home/ubuntu/sat_audit2023/n13m64_full`,
`/home/ubuntu/sat_audit2023/n13m64_twopass`, and analogously for m65.
`validate_bucket.py` reports `symconvbad=0 colorbad=0` for all three buckets, and the v1
witness checker accepts all symmetry files.

n13,m63 first pass has also finished: 115.64 s, 14,708 dynamic clauses = 13,642 symmetry +
1,066 coloring. n13,m62 is still running at report time.

## Cost estimate for m55–66

Measured/observed on this VM:

- m64–66: about 1–2 minutes each for SMS search, plus seconds for the vanilla second pass
- m63: about 2 minutes
- memory: roughly 150–180 MB per single-core SMS process; similar for vanilla CaDiCaL

Figure 3 of the paper implies that hardness increases rapidly toward lower high-range buckets:
m57–58 are in the roughly 10^3–10^4 s color region, m56 around 10^4–10^5 s, and m55 is at the
saturated top end of the scale (at least 10^5 s, but by the experimental cutoff below 3 days).
Thus total cost is dominated by m55/m56. A cautious estimate on this VM is:

- CPU: roughly 2–5 CPU-days aggregate, dominated by m55/m56
- parallel wall time on 8 cores: plausibly 1–2 days; worst-case still bounded by the authors'
  3-day per-instance cutoff if m55 is close to that bound
- memory: about 2–3 GB total for 12 concurrent single-core processes, plus second-pass jobs
- disk: augmented CNFs likely hundreds of MB to several GB per low bucket; two-pass DRAT proofs
  grow quickly as m decreases (19 MB at m66, 68 MB at m64), so reserve tens of GB. Do not use
  direct SMS proof logging; that both fails validation and wrote about 0.8–1 MB/s during probes.

## Blockers / audit holes

1. Exact historical batch commands/scripts are absent from public artifacts; only a reconstruction
   is possible.
2. Public 2023 code did not save symmetry witness permutations; patched locally. This must be
   included in any reproduction bundle.
3. Direct SMS DRAT proofs fail `drat-trim` for n13,m66 in both paper-era and v1 code. Two-pass
   proofs are required.
4. `cutoff=200000` causes occasional `Limit reached` messages. This can make symmetry breaking
   incomplete, but incomplete symmetry breaking only enlarges the search space; it does not make
   UNSAT unsound. The witness-validated clauses that are present still need individual checking.
5. The correctness of the final certificate still depends on (a) the encoding audit, (b) the
   semantic validity of symmetry/coloring clause schemas, and (c) the mathematical reduction from
   dense H4/cost≤23 to n=13 linear spaces with m≥55. The SAT computation itself does not prove
   that bridge.
