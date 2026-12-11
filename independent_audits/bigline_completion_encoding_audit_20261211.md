# Bigline-completion small encoding audit (2026-12-11)

## Kernel-proved mathematical interface

`BiglineCompletionInterface.lean` now proves, with no `sorry`, no `native_decide`, and only
`[propext, Classical.choice, Quot.sound]`:

1. `linearSpace13_biglineCompletion` — if explicit big lines have sizes 3–5 and pairwise
   intersections at most one vertex, then adding every uncovered vertex pair as a pair line
   gives a complete linear space on 13 vertices.
2. `biglineCompletion_bigLinesOf_eq` — conversely, every complete linear space is exactly
   the uncovered-pair completion of its own big lines.  Thus the explicit big-line core and
   the original dense-H4 object carry exactly the same information.
3. `card_add_biglineCost_eq_78` — the exact arithmetic identity
   `m + cost(big lines) = C(13,2) = 78`, where `cost(e)=C(|e|,2)-1`.
   Hence `m≥55` is exactly `cost≤23`; this is not an extra encoding assumption.
4. `denseBiglineInput_bigLinesOf` — the extracted dense-H4 bigline core satisfies sizes
   3–5, linearity, `6≤K≤11`, support at least 12, and cost at most 23.
5. `finiteDenseH4_of_biglineCompletionSAT` — if every `DenseBiglineInput` has a
   13-edge-colorable completion, then the exact `FiniteDenseH4` proposition follows.
6. `big_uncovered_pair_inter_iff_exactly_one_endpoint` and
   `exists_encoding_conflict_of_not_completionColorable` — encoding-level coloring-clause
   soundness for the three conflict types below.

These are reduction/interface theorems only.  They do not yet prove the SAT/co-certificate
computation itself.

## Exact object correspondence

The small object is the explicit family `B` of big lines.  The implicit pair lines are

```text
uncoveredPairs(B) = { {u,v} : no b∈B contains both u and v }.
```

The completed line family is `B ∪ uncoveredPairs(B)`.  Linearity is enough to make this a
complete linear space; no additional pair-covering search variables are needed.  Conversely,
in any complete linear space every vertex pair is covered by exactly one line, so the big
lines determine all pair lines uniquely.

This is the central variable-count compression: the base object uses at most `13*K≤143`
incidence variables for `K≤11` explicit big lines, rather than variables for all `m=55–66`
completed lines.

## Coloring-clause soundness schema

Fix a coloring of all potential completed lines.  If the completed configuration is not
13-edge-colorable, at least one monochromatic intersecting pair of actual lines must exist.
That conflict has exactly one of three shapes:

1. **big/big**: two explicit big lines have the same color and share a vertex.
   The positive witness is the corresponding big/big intersection predicate.
2. **big/pair**: an explicit big line `b` and an implicit pair `{u,v}` have the same color,
   `{u,v}` is uncovered, and exactly one of `u,v` lies in `b`.
   “Exactly one endpoint” is not an extra restriction: because `{u,v}` is uncovered, both
   endpoints cannot lie in `b`; therefore nonempty intersection is equivalent to XOR of
   endpoint incidence.
3. **pair/pair**: two distinct implicit pairs are both uncovered, have the same color, and
   share a vertex.

Therefore every clause whose positive literals exactly enumerate these true conflict
witnesses for a fixed coloring is valid for every noncolorable completed configuration.
This is the same logical schema as SAT2023 coloring clauses, but the intersection predicates
are now partly derived rather than independent primitive variables.

## Auxiliary-variable discipline

The schema is certificate-safe only if every derived witness is rigidly defined.

Required equivalences, not merely one-way implications:

- endpoint-in-big incidence is the primitive bigline variable;
- pair coverage by one big line is equivalent to both endpoint incidences in that line;
- pair uncovered is equivalent to the negation of coverage by every big line;
- big/big intersection is equivalent to the existential shared-vertex predicate;
- big/pair conflict is equivalent to `uncovered(pair) ∧ same color position ∧
  exactly-one endpoint incidence`;
- pair/pair conflict is equivalent to both uncovered predicates plus the static shared-endpoint
  condition.

If an existential auxiliary is left free, a positive occurrence can be made true without any
actual intersection, and a negative occurrence can erase a real intersection.  Even when a
particular completeness argument might choose convenient values for unconstrained variables,
such a clause is not a clean standalone mathematical co-certificate.  The kernel artifact
must therefore expose the full equivalence chain or inline the Boolean formulas so that no
free existential witness remains.

A useful simplification: pair/pair intersection is static once endpoints are fixed, so it
needs no solver search witness.  The only genuinely configuration-dependent derived data are
coverage/uncoveredness and big-endpoint incidence.

## Transport and anchoring status

The Lean file now proves the object-level symmetry infrastructure needed for anchoring:

- `denseBiglineInput_vertexTransport`: vertex relabeling preserves sizes, linearity,
  `6≤K≤11`, support, and cost.
- `sizeCount_vertexTransport`: global size-class counts are vertex-relabeling invariant.
- `uncoveredPairs_vertexTransport` and `vertexTransport_biglineCompletion`:
  vertex relabeling commutes exactly with uncovered-pair completion.
- `completionColorable_vertexTransport`: completion colorability transports both ways
  (using the inverse permutation for the backwards direction).
- `exists_vertexTransport_eq_initialSegment`: any vertex subset of size `s≤13` can be mapped
  onto the fixed initial segment of the same size.
- `biglineCompletionDenseSAT_of_anchored` and
  `finiteDenseH4_of_anchoredBiglineCompletionSAT`: it is sufficient to prove inputs having
  one big edge exactly equal to an initial segment.  The proof is type-uniform: for every
  input it chooses one existing big edge, transports it to the anchor, applies the anchored
  theorem, and transports colorability back.

This is a genuine WLOG theorem at the object level.  It still does **not** justify combining
anchoring with non-invariant positional size ordering or unrestricted SMS canonical clauses.
The anchored encoding must use invariant global size counts or a suitably restricted symmetry
group.

## Positional size ordering is not WLOG

R1's audit exposes a real completeness bug in mixed-composition encodings: fixing sizes by
column position (for example first size5, then size4, then size3) is not invariant under the
full hyperedge-column permutation group used by SMS.  A canonical labeling produced by the
full group need not preserve that positional order.  Consequently valid symmetry-breaking
clauses can combine with a non-invariant base constraint and overexclude real objects.

The same warning applies even more strongly to a static `anchor_first` constraint unless a
complete transport proof shows that the anchor constraint is preserved by the exact symmetry
group being quotiented.

Safe alternatives:

1. **Preferred:** encode only permutation-invariant global size counts:
   exact numbers of size3/size4/size5 lines, plus exclusion of other sizes.  These constraints
   are invariant under all column permutations, so any canonical representative of a real
   object still satisfies them.
2. Positional size constraints may be used only if the symmetry group is restricted to
   size-class-preserving column permutations and the witness checker enforces that restricted
   partition exactly.
3. First-largest-edge anchoring requires an explicit transport theorem: for every object there
   must exist a vertex/edge relabeling in the allowed group sending a largest edge to the fixed
   anchor while preserving all base constraints.  A representative witness alone is not enough.

## Current trust boundary

Safe to trust mathematically now:

- exact bigline-completion correspondence;
- dense arithmetic `m+cost=78`;
- reduction `BiglineCompletionDenseSAT ⇒ FiniteDenseH4`;
- classified coloring-clause soundness;
- all-triple positional encodings are immune to the size-ordering issue because all sizes are
  equal, though anchoring still requires its own transport proof.

Not yet established:

- a kernel-checkable CNF generation/completeness proof for the small encoding;
- rigorous treatment of counter/adder auxiliary variables;
- a CNF-level semantic bridge from indexed columns to the set-based object (edge-column
  numbering is already quotiented out mathematically, but must be constructed explicitly);
- mixed-composition encodings with positional sizes;
- any anchoring rule lacking a full transport proof;
- actual UNSAT/co-certificate coverage for all composition buckets.
