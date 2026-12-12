# Exact artifact obligations for `hlane` in the SI compressed certificate

This note isolates what the SICM/DVFEC artifacts must prove in Lean in order to instantiate
`E19SIBatchCertificateInterface.BatchScanCertificate`.

## Target interface

For a compressed certificate predicate `Cert`, the only scan edge obligation is

```
∀ R x, Cert R → ValidFam R →
  x ∉ R ∧ Legal R x ∧ SizeDominates R x ∧ TiedPass R x →
  ∃ child π, Cert child ∧ child = img π (insert x R)
```

plus the global invariant

```
∀ R, Cert R → ValidFam R.
```

No deletion induction, orbit induction, canonical-catalog correctness, or support-horizon
proof is part of the lane obligation; those are already proved abstractly.

## Candidate-domain completeness

For each parent at level `lev`, the generator enumerates every mask of size exactly
`sz ∈ {3,4,5}` in lexicographic combinations.  A lane exists only when both

```
cost(parent) + costof(sz) ≤ 23
sz ≥ maxLineSize(parent).
```

The first is a necessary consequence of `Legal`; the second is a necessary consequence of
`MaximalSI`.  Candidate masks are not otherwise restricted.  In particular there is no
support, colorability, endpoint-degree, or depth filter.

The level bound `lev≤10` is sound because a level-11 family already has cost at least 22
and no positive-cost insertion can fit under 23; a level-12 family would have cost at least
24.  Thus the finite loop does not omit a valid insertion chain under the cost bound.

## Arithmetic scan equivalence

After the cost-domain prefilter, the executable scan rejects exactly when one of these
fails:

1. every existing line intersects the candidate in at most one vertex (`Legal` linearity);
2. candidate size is at least the maximum parent line size (`SizeDominates`);
3. for equal size, candidate intersection count is at least every tied line's updated
   intersection count (`TiedPass`).

The update orientation is correct: a tied existing line gains one exactly when it
intersects the inserted candidate.  Duplicate candidates are illegal by self-intersection,
so freshness is automatic in the executable scan, although it should remain explicit in
the semantic interface.

The already compiled bridges reduce this obligation to bitplane reflection:

- `legalBits ↔ Legal` (reported but file not yet available for audit);
- plane conflict absence ↔ pairwise intersection cardinality at most one;
- lane hit-count ↔ `icnt`/`interCount`;
- CSA comparator output ↔ `cc>mb ∨ (cc=mb ∧ ¬hit)`;
- `SIScanInsertionOK → SigGood sikey`;
- `MaximalSI ↔ SigMax sikey`.

## Edge/representation obligations

For every lane certified as passing, the certificate must contain exactly one edge in the
scan-chunk edge-order stream.

### Definition/type-0 edge

At first discovery the generator stores the labeled sorted insertion as the child row.
The required Lean fact is the direct finite-set equality

```
childMasks = insert x parentMasks
```

with permutation `Equiv.refl`.  Because rows store sorted masks, this is a finite mask-list
equality/insertion-sort reflection, not a nauty/canonicalization proof.

### Reference edges (type 1 and type 2)

In the packed SICM stream, type 1 is an identity permutation reference and type 2 carries
a packed 4-bit permutation.  For either type, let `π` be the corresponding explicit
permutation.  The required semantic fact is

```
childFamily = img π (insert x parentFamily).
```

Rows are only an encoding of an unordered finite family.  Consequently this equality need
not be proved through sorted-list equality or an insertion-sort reflection.  The compiled
`PlanePermutationBridge.planeSet_imageLinePlane_eq` reflects permutation bitplanes to
`Finset.map e` on each decoded line, and
`UnorderedFamilyImageBridge.familyAt_eq_img_of_bcover` lifts bidirectional row coverage to
unordered family equality without row ordering, duplicate-freeness, or sorting networks.
Sorted masks may still be used as a convenient artifact encoding, but they are not a
mathematical proof obligation.

Orientation is forward:

```
child = img π (insert x R)
```

This matches `CertOrbitStream` and `hlane` directly.  The inverse orientation is needed
only for interfaces phrased as orbit membership from child back to labeled insertion.

No proof is required that nauty canonicalization is correct.  The artifact only needs the
explicit permutation family equality for each reference edge; canonical labels are a
discovery mechanism, not a semantic assumption.

## Parent-plane obligations

The scan arithmetic must be computed from the same parent masks that constitute `R`.
`SIPP0001/SIPQ0001` therefore need bitwise consistency proofs for:

- line masks;
- per-line intersection counts;
- maximum line size;
- cost;
- tied/maxbase masks.

The prototype `parent_planes_exact` demonstrates this shape.  These consistency proofs are
shared across all candidate lanes using the same parent row; they are not per-edge proof
terms.

## Compaction/edge-order obligations

`SILC/SILP` lane payloads and `sicm0001_edgepos.bin` must establish:

1. accepted-lane positions are strictly increasing within each scan chunk;
2. stable delta-bit compaction sends accepted lane at scan position `q_i` to output rank
   `i` without collision;
3. the compacted edge record at that rank is the edge whose labeled candidate is `x` and
   whose parent is `R`.

The strengthened `DeltaBitCompaction` theorem already proves the purely arithmetic part:
strictly increasing source positions imply injective stage positions and final rank
compaction.  Remaining work is connecting lane order, bit decoding, and edge metadata.

## Certified-valid invariant obligations

For root, `ValidFam ∅` is trivial.

For a definition child, `ValidFam` follows from parent validity plus candidate legality
(`validFam_insert_of_legal`).

For a reference child, validity first holds for the labeled insertion and then transports
through the explicit permutation (`ValidFamPermutation.validFam_img`).

Thus `hcertvalid` can be maintained locally per edge.  It does not require a global valid
catalog assumption.

## Current unaudited/missing pieces

The following files have been referenced in session messages but are not yet available in
the parent attachment index, so their exact field order and side conditions remain
unverified here:

- `SizeInterScanSemantics.lean`
- `SizeInterCoverageInterface.lean`
- `E19LegalBitsReflect.lean`
- `E19ScanBridge.lean`
- `PermutationAction.lean`
- `BiglineFamilyBasic.lean`

Until those are independently compiled, the main unaudited risk is a field-order or
freshness mismatch in `ScanInsertionOK`, not a scan-coverage omission in the actual SICM
generator.

## Full index consistency validation performed here

Independent full passes over the generated indexes confirmed:

- `sicm0001_edgepos.bin` has exactly 12,664,768 positions, equal to summed batch `accepted`;
- positions are strictly increasing inside every batch and inside every scan chunk;
- every compacted `(chunk,offset)` position lies within the declared chunk lane count;
- all 74,503 scan chunks pass these checks with zero errors;
- every `(lev,sz)` batch has the same active-row count as the corresponding `SIPP0001`
  parent-row group;
- summing `rows × candidates` over the 33 parent-row groups gives exactly the 231,703,329
  scan lanes in the batch/scanchunk indexes.

Group row counts are:

```
(lev,sz) rows:
(0,3)1 (0,4)1 (0,5)1
(1,3)1 (1,4)2 (1,5)3
(2,3)2 (2,4)6 (2,5)10
(3,3)5 (3,4)24 (3,5)26
(4,3)16 (4,4)115 (4,5)87
(5,3)54 (5,4)484 (5,5)221
(6,3)250 (6,4)3356 (6,5)250
(7,3)1419 (7,4)9205 (7,5)1419
(8,3)9768 (8,4)9768 (8,5)0
(9,3)71311 (9,4)71311 (9,5)0
(10,3)482568 (10,4)0 (10,5)0
```

Thus lane position ordering and parent-row ordering are artifact-consistent.  The Lean
proof still has to reflect the content of those rows, but no index-level mismatch remains.

## Reference-edge bridge audit addendum

`PlanePermutationBridge` and `UnorderedFamilyImageBridge` independently compile rc0 with
clean axioms.  Their direction is correct for SICM: permutation planes map each decoded
input line to `Finset.map e`, and bidirectional row coverage is sufficient for unordered
family equality.  This removes sorting/canonical row order as a mathematical obligation.
The packed-stream correction is also recorded above: type 1 is identity reference; type 2
carries the packed permutation.

### Padding caveat for unordered-row reflection

`SIPP/RMB` rows are zero-padded to width 11.  `familyAt` over all 11 row indices would
decode every padding row as the empty line and incorrectly add `∅` to the represented
family.  Therefore the unordered-coverage theorem must be applied only to the `lev+1`
active child rows (or equivalently to a row-valid mask that excludes padding).  This is an
application-side requirement, not a flaw in `familyAt_eq_img_of_bcover`.

## SIPP row consistency validation

An independent full pass over all 661,684 `SIPP0001` rows confirmed zero errors for:
group level, nonzero strictly increasing active masks, zero padding, line sizes 3–5,
cost, maxsize, self-excluded indexed intersection counts, size-filtered
`maxbase/ismax/tiedcount`, reserved bytes, and absence of active rows with
`sz < maxsize`.

This is data consistency only.  The kernel still must reflect or recompute the same
fields.  In particular sortedness/injectivity, active padding, cost, and maxsize are not
optional metadata: sortedness/injectivity is needed to identify indexed row multiplicity
with finite-set multiplicity, while cost/maxsize directly enter the scan predicate.

## Vacuous tied-size, duplicate, and padding side conditions

Three scan-reflection side conditions must be explicit:

1. When `sz > maxLineSize(parent)` there are no tied lines.  `TiedPass` is vacuously
   true; `SIPP` correctly stores `maxbase=0, ismax=0, tiedcount=0`.  The bitplane pass
   formula also evaluates true because `hit=false` and either `cc>0` or `cc=0`.  Any
   consistency theorem that requires an argmax/tie witness or `OR(ismax)=FULL` is therefore
   too strong and would falsely reject this branch.
2. Indexed row counts must be connected to finite-set `interCount` only after proving
   active-row injectivity (strictly increasing masks in SIPP).  Otherwise duplicate rows
   can make indexed multiplicity differ from Finset multiplicity, depending on whether the
   list model excludes self by index or by line equality.
3. Zero padding rows must not be decoded into the semantic family.  They are harmless as
   bitplane placeholders but must be removed by active-row slicing before applying
   `familyAt` or parent validity theorems.

## Thin indexed-row bridges

`MaskInjectivity.maskToFinset13_inj_on_13bit` and `strictMono_active_injective` compile
cleanly and provide the needed decode injectivity side of sorted active masks.  This is
only injectivity of row encodings; applications still need the correct 13-bit bound.

`ActiveRowSlice.activeRows11` is a correct type-level slice: padding rows cannot enter
`Fin n` family semantics.  It does not by itself prove that `n` equals the actual active
row count; the edge/parent metadata must supply that.  Passing too small an `n` would
truncate real lines, so correct `n` remains an application obligation.

`IndexedInterCountBridge` now proves locally, with clean axioms:

- duplicate-free list intersection counts equal Finset `interCount`;
- index-excluding counts equal line-equality-excluding counts for duplicate-free rows.

This is the exact point where SIPP strict sortedness/injectivity enters the scan
semantics.

## Batch index numerical correction

Independent recount of `sicm0001_batch_index.csv` gives 25,168 total batch rows:
exactly 11 levels times 2,288 candidate masks.  Of these, 20,592 rows have nonzero
active lanes and 4,576 rows are zero-active because their `(lev,sz)` group has no rows.
Offsets are nevertheless continuous across all rows:

```
scan  end 231,703,329   bad 0
edge  end 12,664,768    bad 0
def   end 7,256,375     bad 0
ref   end 5,408,393     bad 0
perm  end 3,805,127     bad 0
chunks end 231,703,329  bad 0 over 74,503 chunks
```

Thus the continuity/factorization conclusion is correct, but the nonzero-row count is
20,592, not 25,167; zero-active rows are still present in the index and must be handled
as empty batches or filtered consistently.

## Erase-index base-count and vacuous-pass bridges

`EraseIdxBaseCountBridge` compiles cleanly after the local indexed-count bridge.  Its
approach is the correct circuit discipline: omit `j=i` from the adder inputs, with no
inclusive-count subtraction or borrow logic.  It does not require duplicate-freeness for
index-level equality; duplicate-freeness is needed only when later collapsing rows to a
finite set.

`TiedPassVacuity` is semantically correct after adjusting its import path for the E19m
tree: if candidate size strictly exceeds every parent line size, there is no tied line,
`TiedPass` is vacuous, and scan maximality follows.  This matches the zero-`maxbase`,
zero-`ismax` encoding and confirms that no argmax witness may be required in that branch.

## Bitplane scan-logic alignment obligations

Static audit of `BitplaneScanLogic` confirms the intended formulas: candidate hit planes
are ORs over candidate vertices, conflict planes detect a line containing a pair of
candidate vertices, and pass is `(cc>mb) ∨ (cc=mb ∧ ¬hit)`.  Two side conditions are not
inherent in the definitions and must be explicit in the certificate:

1. `hitMaxPlane` uses `ics.zip ams`, so unequal or misaligned lists silently truncate.
   Parent-plane consistency must prove `ics.length = ams.length` and pointwise row
   alignment (including active/padding policy), not just equal count values.
2. Legality reflection requires the `pairs` input to enumerate all unordered pairs of
   distinct candidate vertices.  Missing pairs can hide a two-point intersection;
   duplicate pairs are harmless mathematically but wasteful.  Candidate vertices must be
   the decoded candidate set, not a padded or stale row.

`fullMask width` correctly makes inactive partial-chunk lanes fail; scan semantics should
therefore only be asserted for active lanes satisfying `lane < width`.

## Lane-domain cost and size certificates

Because cost-failing and size-dominated candidates are removed before lane numbering, the
bitplane `takePlane` does not need to re-evaluate those predicates lane-by-lane.  However
the parent-row certificate must prove the active-row domain facts for each `(lev,sz)` row:

```
cost(parent)+costof(sz) ≤ 23
sz ≥ maxLineSize(parent)
```

These are semantic obligations, not just generator metadata: without the first, bitplane
legality does not imply `Legal`; without the second, lane existence does not imply
`SizeDominates`.

## Candidate-order completeness validation

Independent validation confirms that all 11 levels contain exactly the same ordered
2,288-row candidate sequence.  For sizes 3/4/5 the candidate counts are exactly
286/715/1287; masks are unique, have the correct popcount, are below `2^13`, and use
consecutive candidate indices.  There is no sentinel row: the final zero-active rows are
real empty candidate batches whose offsets also serve as terminal offsets.

This is strong data-level evidence of candidate-domain completeness.  The Lean proof still
needs a reflection theorem showing that this artifact order enumerates every size-3/4/5
`Finset (Fin 13)` exactly once, but no sparse sampling or level-dependent order mismatch
is present in the data.

## Candidate completeness by counting

`SICandidateEnumeration.lean` now proves the order-independent completeness theorem:
a nodup list of `choose(13,k)` distinct 13-bit masks, each with popcount `k`, represents
every `k`-element `Finset (Fin 13)`.  It also gives the exact scan counts
`choose(13,3)=286`, `choose(13,4)=715`, and `choose(13,5)=1287`.

Consequently the candidate-order artifact need not be reflected through its recursive
enumeration order.  It is sufficient to verify, for each size-specific candidate list,
the four inexpensive properties: length, 13-bit bounds, popcount, and nodup.  Cross-level
identical order is still useful for packing/indexing, but it is not a mathematical
completeness obligation.

## Definition-edge coverage bridge audit

`FamilyInsertCoverageBridge` and `DefinitionEdgePlaneBridge` compile independently with
only the standard three axioms.  The direction is correct: forward bits cover every parent
row and the candidate in the child; backward bits force every active child row to be either
a parent row or the candidate.  No sorting, canonicalization, or duplicate-free hypothesis
is mathematically necessary because equality is proven for unordered finite-set images.

Remaining artifact obligations are positional rather than structural: slice exactly the
active parent/child rows, use the candidate bitplanes for the same scan lane, and validate
the three coverage bits lane-wise.  `ones` remains only a bitplane all-ones witness and is
not an active-lane mask.  If these are supplied, definition-edge family equality is already
the exact `insert candidate parent` semantic required by `hlane`.

## Tied-pass algebra audit

`TiedPassAlgebra.scanPass_formula_iff_all_updated` is mathematically correct and compiles
with only the standard axioms.  The argument relies on exactly two inputs: every tied-line
base count is at most `mb`, and at least one tied line attains `mb`.  In the `cc=mb` case,
a hit on a non-argmax tied line cannot exceed `mb` because its base is strictly below `mb`;
hence only argmax-hit planes are needed.

This theorem should be instantiated on the same-size filtered row subfamily, not the raw
parent rows.  It complements the vacuous no-same-size branch.  The remaining interfaces are
therefore precisely: erase-index base counts, candidate hit planes, candidate hit count,
filtered maximum/argmax planes, and active-row slicing.

## Direct `TiedPass` formula bridge audit

`scanTieFormula_iff_tiedPass` is directionally and semantically correct.  The `cc` input
must be the full parent `interCount F x`, including intersections with smaller lines:
smaller lines cannot tie lexicographically, but they still contribute to the candidate's
own SI key.  The `mb`/argmax inputs are restricted to same-size lines.  This distinction is
exactly what the SICM implementation uses and is not a mixed-size error.

The theorem intentionally requires an argmax witness; the no-same-size case is handled by
`TiedPassVacuity`.  With these two branches, the remaining bitplane obligations are only
the arithmetic reflections of full candidate `cc`, same-size filtered `mb`, and
argmax-hit.  I independently compiled the bridge rc0 with only standard axioms.

## Candidate hit-count bridge audit

`CandidateHitCountBridge` compiles cleanly and has the correct semantics.  The row hit
count is over **all** parent rows, including smaller lines, because it represents the
candidate's own SI intersection count.  Size filtering belongs only to maxbase/argmax.
The `Nodup` premise is required to convert indexed rows to a finite-set sum; the
freshness premise removes the self-exclusion condition because the candidate is not one
of the parent rows.  Both premises are already necessary scan-domain facts, so this
bridge introduces no extra mathematical burden.

## Indexed pairwise bridge and legality workload

`IndexedPairwiseBridge` is correct: checking each row-index pair `i<j` once implies the
finite-set pairwise-linearity condition, even without duplicate-freeness.  This is the
right static shape for establishing parent validity.

For scan lanes, parent-internal pairs need not be rechecked when `hcertvalid` already
maintains parent validity.  The existing `BitplaneScanLogic.illegalPlane` is already of
the cheaper form: it checks pairs of candidate vertices against parent lines, i.e. at most
`choose(5,2)` vertex pairs across at most 11 active rows.  It does not inherently check
all child row pairs.  Therefore any implementation that additionally validates child
parent-parent pairs per lane is redundant; the mathematically required lane workload is
only candidate-parent conflicts plus scan maximality arithmetic.

## Scan-to-maximality bridge audit

`maximalSI_insert_of_scanTieFormula` is correct and keeps freshness explicit through
`x ∉ F`.  The five semantic inputs are sufficient.  Although the size premise is written
as `msz ≤ x.card`, the argmax premise makes the theorem effectively usable only in the
equal-size branch: when `msz < x.card`, no same-size parent line can exist, so the correct
nonvacuous greater-branch remains `maximalSI_insert_of_gt_maxsize`.  There is no hidden
branch confusion, but callers should not waste work trying to synthesize an argmax witness
in the greater branch.

## Take-plane integration and insertion-conflict audit

Static audit of `BitplaneTakeScanBridge` shows no full-child-pair redundancy: its
`illegalPlane` input is the candidate-pair list, so the lane check is candidate-vs-parent
conflict only.  Parent-internal linearity can therefore come from the `hcertvalid`
invariant, as required.

The hard boundary is `hfull : foldOr ... amOf = fullMask width`.  This demands a true
argmax bit at the lane and is therefore valid only for the equal-size branch.  For
`sz>maxLineSize(parent)` there is no same-size line, so this premise is impossible; the
correct branch must instead use `maximalSI_insert_of_gt_maxsize` and must not try to
validate maxbase/argmax evidence.  This is a completeness branching requirement, not an
unsoundness in the equal-size theorem itself.

`IndexedInsertionLegalityBridge` compiles cleanly and has the right direction: a false
indexed conflict OR is exactly pairwise intersection at most one for every row in the
finite-set family.  No nodup or lane-dependent pair-completeness artifact is needed for
this candidate-vs-parent check.

## CRITICAL: filtered maxbase must not bound smaller lines

The semantic case files are correct: `scanInsertionOK_of_scanTieFormula` requires
`interCount R m ≤ mb` only when `m.card = x.card`, and the larger/root branch is vacuous.
Both compile rc0 with standard axioms.

However, static inspection of `LaneInput.takePlane_true_of_scanInsertionOK` strongly
suggests that `tiedMaxLineConsistent` is being used as an **unconditional** per-row bound
`base(row) ≤ mb`.  That would be too strong for mixed-size equal scans.  Concrete SIPP
counterexample at `(lev,sz)=(3,4)`:

```
parent masks: 0x0007, 0x0019, 0x00e2
sizes:        3, 3, 4
base counts:  2, 1, 1
filtered same-size mb: 1
smaller-line maximum base: 2
```

The size-4 line is the only same-size line, so the correct filtered maxbase is 1.  Yet a
smaller triple has base count 2.  This does not affect SI maximality because smaller lines
cannot tie lexicographically.  Across SIPP, 6,163 active equal-size rows have some smaller
line whose base exceeds filtered `mb`.  Therefore any bitplane consistency condition that
imposes `base≤mb` on all rows is not complete and will falsely reject valid lanes.  The
bound must be conditional on `card(row)=candidate_size`; only argmax-hit needs the
same-size filter.

This is an interface completeness bug, not a soundness bug: proofs using the stronger
premise remain sound but cannot cover all artifact lanes.

## Constant-DAG / `sat_step` cost assessment

The kernel-side assessment of `sat_step` is consistent with independent inspection.  Its
mathematical shape is reusable: candidate legality is already candidate-vs-parent only,
and `attemptOK` is essentially the needed permutation/set-equality edge witness.  However
its executable data shape cannot be used as a per-state replay engine: a scalar loop over
2,288 candidates for each of 7.25m states is the wrong complexity class, and explicit
`mem`/node constants recreate the rejected constant-DAG blowup.

Benchmark literals support the same conclusion.  In `BenchSIScanOpt65536.lean`, about
86% of the 5.7MB source is hex literal data; the 286 expected planes contribute about
3.05MB of hex digits and parent line planes about 1.65MB.  Parent-plane reuse is therefore
not optional.  The exact artifact sharing factor is 400.55 scan chunks per parent-plane
chunk (74,503 scan chunks versus 186 parent chunks).  Repeating parent constants inside
scan-chunk certificates would multiply input data by hundreds; caching parent facts by
`(lev,sz,chunk_in_batch)` is mandatory.

The correct architecture is therefore: scan-position compressed stream plus shared parent
facts; use `sat_step` only as the semantic theorem shape for individual edges, not as a
node-by-node executable replay loop.

## Terminal target exactness validation

Independent parsing of `target_rows_sicm0001.bin` confirms 7,157,240 rows, strict
increasing `gi`, consecutive target ordinals `no`, levels in `6..11`, and no support<12.
Support distribution is 1,123,151 rows at support 12 and 6,034,089 at support 13.

The arithmetic cross-check also closes: total stream states with `K≥6` from level counts
is 7,254,409, exactly `7,157,240 + 97,169`.  Thus the terminal target set is exactly the
`K≥6 ∧ support≥12` stream subset, not a heuristic sample.  Remaining terminal obligations
are kernel reflection of the extraction predicate and cyclic oracle, not artifact
alignment.

## Terminal support reflection and cyclic validation

`IndexedSupportPlaneBridge` compiles cleanly and has the correct union direction.  It is
indexed over active rows only, so zero padding is excluded; duplicate rows are harmless
because support is a finite-set union.  `K≥6` remains an active-row-count fact and
`support≥12` still needs the mask/cardinality bridge, but no full dense-input recheck is
needed.

Independent cyclic validation required a tooling correction: the validator source initially
hardcoded `/tmp/target_rows_qs0006.bin` even when validating the SICM certificate.  After
changing only the target path to `/tmp/target_rows_sicm0001.bin` and recompiling, the full
check passes exactly: `VALID rows 7157240 valid 7157240 greedyfail 0`.  This was a harness
path issue, not a certificate failure.

## Catalog validity executable reflection

`ValidBlocksBitsReflection.lean` compiles cleanly and gives, under `wfBlocks bs`, an exact
iff between executable `validBlocksBits` and semantic `ValidFam` of the decoded row set.
It checks size 3..5, pairwise intersection at most one, and cost at most 23.  The
well-formedness premise is essential at the encoding layer because semantic Finset
validity cannot see duplicate list entries or high mask bits.

`DenseTargetExtraction.lean` and `ValidFamCardBound.lean` also compile cleanly.  Their
terminal extraction direction is correct: for a valid certified state only active count
`K≥6` and support `≥12` are needed; `K≤11` follows from cost, and bigline cost agrees
with scan cost on size-3/4/5 lines.

## One-hot count bitplane boundary audit

`OneHotCountStep` and `OneHotCountBitplane` compile cleanly, and the lane-wise increment
logic is correct.  However `selectPlane`'s first disjunct is not masked by `ones`, so the
claimed outside-width zero property requires width-trimmed inputs or a definition change
to `ones &&& cond &&& a`.  In addition `oneHotIncPlane` lacks the lane-wise step's `k>0`
guard; the k=0 lane is correct only if the caller supplies a zero previous plane.

## Confirmed mixed-size completeness defect

The reverse completeness proof in `BitplaneTakeScanBridge` establishes `hmax` by
`intro i _htie` and then `exact hcons.1`, never applying the same-size hypothesis.  Since
this proof is reported to compile, the first component of `tiedMaxLineConsistent` must be
an unconditional base-count upper bound.  This confirms the mixed-size mismatch inferred
from SIPP: 6,163 equal-size scan rows have a smaller line whose base exceeds the filtered
same-size `mb`.  Such rows are semantically valid but cannot satisfy the Lean premise, so
the reverse theorem cannot cover the actual artifact.

Required correction: make the base-bound component conditional,
`line.card = candidate_size → base ≤ mb`, while keeping the argmax bit tied to
`line.card = candidate_size ∧ base = mb`.  Using an unfiltered maximum over smaller lines
is not a valid alternative because lexicographically smaller lines cannot tie the
candidate.

The corrected `OneHotCountBitplane` now masks both mux branches and has explicit
outside-width false lemmas.  It independently compiles cleanly.  The remaining k=0
contract is correctly documented: the caller must pass a zero previous plane.

## Independent quick-scan mask reflection

`QuickScanMaskReflection.lean` compiles cleanly and gives an exact executable/semantic iff:
`quickScanMask bs (encode x) = true ↔ SIScanInsertionOK (decoded bs) x`, assuming
`wfBlocks bs`.  It combines legality, size dominance, and tied pass.  Intersection counts
explicitly exclude the row itself with a mask inequality and never use subtract-one; tied
pass is conditional on equal size, avoiding the confirmed mixed-size completeness defect.
This is a reference implementation for the remaining `quickScan` completeness obligation.

## Catalog validity dense-cost adapter

`ValidBiglineCostReflection.lean` compiles cleanly.  It proves `biglineCost = costF` for
size-3/4/5 families and reflects `validBlocksBits` exactly onto the dense-H4 cost
convention (`size3..5`, pairwise intersection at most one, cost at most 23).  Together
with `QuickScanMaskReflection`, this supplies independent reference implementations for
two of the three remaining catalog obligations; only root membership is outside these
files.

## Explicit catalog row-list/root reflection

`CatalogStateListReflection.lean` compiles cleanly and gives exact boolean reflection for
row-list validity and root membership.  `RootCatalogValidity.lean` also compiles; the
empty row is well-formed and valid.  These are representation-level components only: the
remaining artifact-specific step is extracting the compressed stream's definition states
as the corresponding row list.

## Terminal composition distribution cross-check

Independent parsing confirms exactly 20 exact-composition classes.  The largest are
3,140,338 rows `(9,1,0)` and 2,714,563 rows `(11,0,0)`, followed by 470,945 `(10,0,0)`,
465,360 `(8,1,0)`, and 151,936 `(6,2,0)`.  This validates the proposed composition ×
permutation batching as an execution-scheduling optimization only; it does not alter the
per-row oracle semantics.

## SI saturation-step and row-index bridge audit

`SatCheckNodeWith`, `SISatStepInterface`, `CatalogIndexReflection`,
`RowCatalogCertificate`, and `RowIndicesBridge` independently compile cleanly.  The
corrected checker uses SI `quickScanMask` for candidate acceptance, so scan-rejected
legal candidates no longer consume witnesses.  `scanNodeValid` includes index-range
validation, eliminating silent `getD` fallback as a representation concern.  The
candidate-catalog membership step through `legalBits_core` is correct because
`blocksOf core candL t` is definitionally `core ++ t.map ...`; witness orientation is
labeled child -> representative, as required for a reference edge.

`RowIndicesBridge` is mathematically correct: membership of every row mask in `candL`
is sufficient for in-range indices and exact reconstruction of the row.  The remaining
obligation is computational/evidential, not mathematical: stream-generated positions or
a mask→index table must prove the same membership/index equality without linear
`idxOf` replay.  No semantic scan adaptation gap remains in this interface, apart from
a possible namespace-level bridge between `SIScanInsertionOK` and upstream
`ScanInsertionOK`.

## Node-local prefilter inclusion bridge

`NodeLocalPrefilterBridge.lean` compiles cleanly.  Because `legalBits` is the first
component of SI `quickScanMask`, every semantic scan insertion necessarily belongs to
`candList bs`; consequently `candCost (candList bs)` and any larger node-local candidate
list are complete for scan insertions.  This closes the mathematical prefilter-inclusion
obligation.  What remains is purely computational evidence that an optimized compressed
candidate list contains that exact prefilter (or all passing lanes), not another semantic
scan theorem.

## Exact-H4 completion reconstruction audit

The semantic reconstruction gap is already closed by existing compiled interfaces:
`biglineCompletion_bigLinesOf_eq` proves that a complete linear space is exactly the
uncovered-pair completion of its large blocks, and `TerminalColoringBridge` already
transports terminal certificate colorings both to and from vertex-permutation images.
`SIFinalReduction` compiles these into `finiteDenseH4_of_si_certificates`.

For direct use at the reduced `ExactH4Input` structure,
`ExactH4CompletionReconstruction.lean` now compiles cleanly and instantiates:
completion equality, terminal-certificate coloring of the ambient exact input, and both
orientations of orbit/terminal transport.  Consequently ordering, sorting, and mask/list
encoding are only certificate representation issues; no additional pair-reconstruction
mathematics is needed downstream.

## Vertex-degree formulation of SI scan

`PureTripleDegreeScan.lean` and `VertexDegreeMaskReflection.lean` compile cleanly.
For any linear parent family and legal fresh candidate, candidate intersection count is
exactly the candidate vertex-degree sum; for any existing line, base intersection count
is degree sum minus line cardinality.  Therefore

```
TiedPass F x iff sig F x >= sig F m - x.card + hit
```

over same-size parent lines.  The subtraction is constant within each scan lane, and no
line-by-line intersection counters are mathematically needed.  Mask-level executable
vertex-degree counts (`degBits/sigBits`) are reflected exactly.  Cost-20 active parents
(numbering 482,568) have only 142 sorted vertex-degree sequences, suggesting substantial
shared precomputation even though hit planes still depend on the full incidence pattern.

## SICM stream compression measurements

Sequential parse of `/tmp/sicm0001.bin` (55,525,900 bytes) confirms edge types
7,256,375 / 1,603,266 / 3,805,127.  Child ids have empirical entropy about 21.06 bits,
close to the current 24-bit field, so little child-id compression is available.
Permutations have only 302,863 distinct values and empirical entropy 11.37 bits/type2 edge,
far below the current 52-bit direct encoding.  Weighted permutation structure is also
special: 58.8% are involutions, 28.6% are single transpositions, and mean moved points
are 6.927/13.  Thus permutation-aware encodings are the main stream compression target.
A negative compression result: canonical catalog states are already orbit representatives,
so no additional deduplication is possible by merging parents up to vertex permutation.

Cost-20 scan parents are exactly the 482,568 pure-triple K=10 states; cost-18 scan rows
are pure-triple K=9 states.  This strengthens the case for a specialized pure-triple
vertex-degree scan implementation for the dominant scan lanes.

## Mask-node shard prototypes

Two neutral mask-direct shard prototypes were generated because the newest upstream
mask-direct Lean core is not visible in the parent attachment index:

- `sicm_masknodes100.csv`: first 100 lowest state-id outgoing-pass parents, 36,520 edges;
- `sicm_masknodes_cost20_stride100.csv`: 100 stride-sampled cost20/level10 parents, 1,296 edges.

Edges preserve original candidate-major scan encounter order.  Fields are parent state,
level, direct parent masks, candidate mask, child state, stream type, and raw 52-bit
permutation.  The cost20 sample is for format/density estimation only; its type0 fraction
is scan-order biased.  Global parent-cost type counts are:

```
cost18: type0 3,668,248 / type1 193,423 / type2 1,209,035
cost20: type0 2,729,981 / type1 1,375,325 / type2 1,615,427
```

SIPP duplicate rows were checked for parent-mask consistency: 576,852 unique parents,
zero inconsistent duplicates.
