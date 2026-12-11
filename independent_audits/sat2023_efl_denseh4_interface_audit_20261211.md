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
For `n=13`, `(n−1)`-reduced means that the intersection graph has a nonempty selected
subgraph containing every hyperedge of size at least 3, with minimum intersection degree
at least 12.  The encoding explicitly requires at least 13 selected hyperedges; that
cardinality is already forced by minimum degree 12.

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
  Proposition 9 and the `m′≥m` reduction are unnecessary for this exact leaf.  The
  20-line cardinality of the dense-H4 core is used only to make the selected reduced
  subgraph manifestly nonempty;
- the interface also contains `finiteDenseH4_of_sat2023_strong`, which uses a stronger
  degree-13 reducedness statement aligned with the intended chromatic-index-14 SMS
  search.  This is particularly useful because the dense-H4 core has degree exactly 13,
  so it satisfies even the stricter encoding-level interpretation without reduction;
- most importantly, the interface now proves the pair-cost identity
  `78 = Σ_{a∈L} C(|a|,2)` for every complete linear space.  Since finite dense H4 has at
  least six large lines and each contributes at least `C(3,2)−1=2` cost, its cost is at
  least 12 and hence `m≤66`.  Therefore the exact leaf needs only the twelve buckets
  `55≤m≤66`, not all of `55≤m≤78`.  The theorem
  `finiteDenseH4_of_sat2023_strong66` isolates exactly that smaller computational input.
  The interface also splits this into per-bucket propositions `SAT2023StrongBucket m`
  and a kernel-clean combinator `strong66_of_buckets`, so verified artifacts for
  m62–m66 can be integrated immediately while m55–m61 remain separate proof obligations.

This is an interface theorem, not yet a verification of the SAT computation itself.

## Exact semantic alignment

The interface uses the same semantics as the paper:

- edge coloring means a color assignment to hyperedges such that intersecting hyperedges
  receive distinct colors;
- a linear space is covered and has all edge sizes at least 2;
- the selected reduced family may include pair edges and is not required to be critical;
  minimum degree in its induced intersection subgraph is the only degree requirement;
- colors are fixed labels `Fin 13`.  The paper allows a hyperedge temporarily to receive
  multiple colors in the SAT encoding, but extra colors can be dropped, so this is
  equivalent to the single-function formulation.

The encoding’s SMS symmetry group is row/column permutation of the incidence matrix.
Consequently any independent certificate audit must justify transport across hypergraph
isomorphism and vertex relabeling, not merely check one canonical representative.

## Encoding-level observations

The v1/paper-era `encodings/efl.py` encoding matches the linear-space semantics closely:

- intersection variables are equivalent to the existence of a shared vertex;
- clauses forbid two hyperedges sharing two vertices, enforcing linearity;
- common-hyperedge variables plus one clause per vertex pair enforce coverage;
- hyperedge size at least 2 is enforced.  Duplicate hyperedges need no separate ban:
  two duplicates of size at least 2 would violate linearity;
- the encoding also requires every vertex to lie in at least two hyperedges.  This is
  redundant in the dense range: if a vertex occurred in only one hyperedge, coverage would
  force that hyperedge to be universal, after which no other hyperedge of size at least 2
  could coexist linearly.  Hence such a linear space has only one hyperedge, contradicting
  `m≥55`.  This bridge is now kernel-proved as
  `vertex_degree_atleast_two_of_linearSpace13_of_two_edges`.

The `--selectCriticalSubgraph i` encoding requires at least `i` selected hyperedges,
forces every large hyperedge to be selected, and requires every selected hyperedge to
have at least `i−1` selected intersection neighbors.  The documentation describes this as
`(i−1)`-reduced.  For the published EFL search the natural parameter is one more than the
coloring target: the documented `n=10` example uses `--selectCriticalSubgraph 11` together
with `--min-chromatic-index-hypergraph 11`.  Thus the analogous `n=13` computation would
use parameter 14 and enforce degree 13, stronger than the literal `(13−1)`-reduced
Theorem-14 statement.  The exact run scripts should be checked if reconstructing the
computation; fortunately dense-H4 satisfies either interpretation.

## Certificate-chain simplifications

Two parts of the propagator logic are easier to certify than they first appear:

1. **Coloring clauses.**  The abstract soundness schema is now kernel-proved as
   `coloringClauseSatisfied_of_not_indexedEdgeColorable`.  A clause derived from a color assignment `c:E→[13]` is the
   disjunction of intersection variables over monochromatic pairs of hyperedges.  Every
   non-13-colorable hypergraph satisfies every such clause, because every color assignment
   has some intersecting monochromatic pair.  Therefore the correctness of the coloring
   solver is irrelevant to the final certificate.  The checker only needs to validate the
   clause schema, variable indices, hyperedge count, and color bound.  If a colorable
   candidate is missed, search merely does extra work; if a noncolorable candidate is
   called colorable, the valid clause still does not prune it.
2. **Symmetry clauses.**  The minimality implementation does not need to be trusted if
   each clause is accompanied by its permutation witness.  For the hypergraph encoding the
   permutation must preserve the two incidence-matrix parts (vertices and hyperedge
   columns).  An independent checker can verify lexicographic domination over the finite
   edge-variable order, as in the newer `sym_clause_checker.py`.  This proves that only
   non-canonical representatives are excluded, so at least one representative of every
   isomorphism class remains.

The remaining hard certificate obligations are the semantic correctness of the base CNF
encoding and a kernel-checkable LRAT/DRAT proof of UNSAT for the augmented formula.
The Lean interface now includes kernel-clean vertex-relabeling transport lemmas:
linear-space preservation, degree-13 reducedness preservation, and backward transport of
edge colorability.  Thus the isomorphism-transport portion of the certificate chain is no
longer merely informal.

## Independent two-pass status

R1 independently confirmed the strong parameter reconstruction
`--selectCriticalSubgraph 14 --min-chromatic-index-hypergraph 14` for `n=13` and validated
two-pass vanilla-CaDiCaL DRAT certificates for `m=64,65,66`; direct propagator DRAT files
are not valid certificates.  This supports using the strong degree-13 interface as the
primary computational endpoint.  The bucket set is exactly right: the new cost theorem
shows dense H4 never needs `m>66`.  Lower buckets remain computationally expensive and the
historical batch scripts are unavailable, so this is not yet a complete certificate.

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

A precise implementation gap makes this more than a routine audit: in paper-era commit
`a442fd2`, `res.permutation` is populated internally, but the code that would print it to
`--symClauses` is commented out.  The emitted symmetry-clause file contains signed edge
literals only.  `--print-added-clauses` emits custom-learned clauses as DIMACS-like lines
without labeling which are symmetry clauses and which are coloring clauses.  Therefore the
public paper-era implementation/output format does not by itself supply the permutation
witnesses promised by the paper text; a certificate reconstruction likely requires patching
or rerunning SMS with witness output enabled, or using the newer JSON witness format and
adapting it to the hypergraph/bipartite variable order.

Thus a kernel-level or independently trusted use of Theorem 14 still needs an audit of:

- the CNF encoding of linearity/coverage/reducedness;
- the SMS symmetry-clause witnesses and their permutations;
- the separation/validation of coloring clauses;
- the final LRAT/DRAT proof for the augmented formula;
- the meta-theorem that excluding canonical/colorable objects preserves the desired
  counterexample search.

The public repository does not appear to contain ready-made n=13/m55–78 proof logs.
Release v1.0.0 has no downloadable proof artifacts.  The paper-era source snapshot is
commit `a442fd2` of `markirch/sat-modulo-symmetries` (2023-07-26).

The newer `leansolving/leansms` project is relevant but not a drop-in solution.  It verifies
simple-graph SMS pipelines in Lean using a two-phase symmetry-clause plus LRAT method,
but its shipped encodings are for graph properties such as triangle/clique/degree/girth,
not hypergraph incidence matrices, reduced linear spaces, or learned hypergraph coloring
clauses.  Its instance theorems also use `native_decide` for artifact checking, so they do
not satisfy the stricter kernel-only/no-native-decide requirement without additional work.
