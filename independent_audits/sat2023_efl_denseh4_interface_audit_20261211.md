# SAT 2023 EFL dense-H4 interface audit

## Exact source statements

Kirchweger–Peitl–Szeider, SAT 2023:

- **Conjecture 8 / EFL′**: every `(n−1)`-reduced linear space with `n` vertices and
  `m` hyperedges is `n`-edge-colorable.
- **Proposition 9**: if there is an ordinary EFL counterexample with `n` vertices and
  `m` hyperedges of size at least 2, then there is an EFL′ counterexample with `n`
  vertices and `m′≥m` hyperedges.
- **Theorem 14**: EFL′ holds in particular for `n=13` and
  `m∈[13,32]∪[55,78]`.

Here a linear space is a covered linear hypergraph with all edge sizes at least 2.
For `n=13`, `(n−1)`-reduced means that the intersection graph has a selected subgraph
containing every hyperedge of size at least 3, with minimum intersection degree at
least 12.

## Applicability to finite dense H4

The black-box reduction is logically valid, provided Theorem 14 and Proposition 9 are
kept separate:

1. the finite dense H4 input is already a complete linear space on 13 vertices;
2. suppose it is not 13-edge-colorable;
3. Proposition 9 yields a reduced counterexample with `m′≥m≥55` edges;
4. linearity plus edge size at least 2 implies `m′≤C(13,2)=78`;
5. Theorem 14 colors that reduced counterexample, contradiction.

No support, cost, chromatic-critical, high-pair, lowclique, or enumeration hypothesis is
needed for this reduction.  Those extra dense-H4 assumptions are redundant once the
object is a complete linear space with at least 55 lines.  Even Proposition 9 is redundant
for the exact leaf because its critical-core assumption already implies reducedness.

It would be imprecise to cite Theorem 14 alone as an ordinary-linear-space theorem:
the theorem is only about reduced EFL′ spaces.  Proposition 9 is an essential input.

## Lean interface status

`SAT2023EFLInterface.lean` in the handoff:

- compiles locally with `lake env lean`, rc0;
- printed axioms for both main theorems are exactly
  `[propext, Classical.choice, Quot.sound]`;
- contains no `sorry` and no `native_decide`;
- proves the elementary `m≤78` pair-counting lemma as
  `card_le_78_of_linearSpace13`;
- therefore `finiteDenseH4_of_sat2023` needs only two external mathematical inputs:
  `SAT2023Proposition9Reduction` and `SAT2023Theorem14N13Dense`;
- more importantly, the exact dense-H4 critical-core hypothesis already supplies a family
  containing all large lines with intersection degree at least 13.  Hence every finite
  dense-H4 input is already `(13−1)`-reduced, and the direct theorem
  `finiteDenseH4_of_sat2023_direct` needs **only** `SAT2023Theorem14N13Dense`.
  Proposition 9 and the `m′≥m` reduction are unnecessary for this exact leaf.

This is an interface theorem, not yet a verification of the SAT computation itself.

## Certificate/DRAT caveats

The paper explicitly states the following limitations:

1. the DRAT proof certifies the CDCL solver reasoning over the formula augmented by
   propagator clauses;
2. symmetry-breaking clauses are not semantically certified by the DRAT proof itself;
   the authors store permutations and use a separate script to check those clauses;
3. coloring clauses are also propagator-added constraints.  Their soundness is a meta
   argument: any hypergraph excluded because it is colorable by a previously learned
   coloring cannot be a counterexample;
4. the paper-era CaDiCaL proof production is described as experimental.

Thus a kernel-level or independently trusted use of Theorem 14 still needs an audit of:

- the CNF encoding of linearity/coverage/reducedness;
- the SMS symmetry-clause witnesses and their permutations;
- the separation/validation of coloring clauses;
- the final LRAT/DRAT proof for the augmented formula;
- the meta-theorem that excluding canonical/colorable objects preserves the desired
  counterexample search.

The public repository does not appear to contain ready-made n=13/m55–78 proof logs.
The paper-era source snapshot is commit `a442fd2` of
`markirch/sat-modulo-symmetries` (2023-07-26).
