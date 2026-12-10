# Hindman split colorings and the R2.H2 finite leaf

Status: independent audit/prototype, 2026-12-10.  This note separates (a) the
fully rigorous Hindman extension argument, (b) the very large computation in the
recent Varadarajan preprint, and (c) a compact computation restricted to the
28,679 terminal rows already enumerated for the reduced R2.H2 leaf.

## 1. Hindman's split-coloring mechanism

Use Hindman's dual language.  A **small intersection family** is a finite family
of finite sets, every set of size at least 2, with pairwise intersections of size
at most 1.  In our application the sets are the large hypergraph blocks; their
intersection graph is the block-intersection graph.

For a small intersection family `S` whose union is `{1,...,n}`, a **split
coloring** is a proper coloring `f` of its sets with colors `0,...,n-1` such
that every set `A` satisfies

```text
min A > f(A)    or    max A <= f(A).
```

Thus the color assigned to a set lies strictly before the first point of the
set, or at/after its last point.

### Extension lemma (Hindman Theorem 3.2)

If a linear space/complete small-intersection family on `{1,...,n}` has a split
coloring, then the space obtained by adding point `n+1` and joining it to every
old point by a 2-line also has a split coloring.

The construction is explicit:

1. Keep the color of every old line `A` with `max A <= f(A)`.
2. Among the other old lines:
   - move color `0` to the new top color `n`;
   - replace each positive color `c` by `c-1`.
3. Give the new pair `{i,n+1}` color `i-1`.

The printed proof in Varadarajan's Lemma 10.2 supplies the missing correctness
check.  For every final color `c<n`, the lines of that color are of three kinds:

- unchanged old lines of old color `c`, contained in positions `1..c`;
- shifted old lines of old color `c+1`, contained in positions `c+2..n`;
- the new pair `{c+1,n+1}`.

Each group is internally disjoint because the original coloring was proper, and
the three position intervals/singletons are mutually disjoint.  Lines moved to
color `n` were precisely the old color-0 lines, hence already disjoint.  The
split inequalities are immediate from the construction.  This argument is short
and very suitable for Lean.

### Consequence for high-support leaves

Let `H` be a linear hypergraph on `n` vertices, and let `W` be the union of its
edges/blocks of size at least 3.  If `|W|=w`, complete the induced big-line
family on `W` by adding all uncovered pairs inside `W`.  If some ordering of
`W` admits a split coloring of this completion, iterated use of the extension
lemma adds the remaining `n-w` outside vertices (all incident only to 2-lines)
and yields an `n`-coloring of the full completion.  Restricting to `H` gives
the desired edge coloring.

Hence the finite high-support leaf does **not** require a round-robin normal
form.  It suffices to establish split colorings of the relevant reduced big-line
completions.

## 2. Varadarajan preprint: scope and certificate limitations

Balakrishnan Varadarajan's 2026-12-04 preprint
`https://doi.org/10.5281/zenodo.24848504` claims:

- EFL for `n=13` and `n=14` by enormous linear-space computations;
- Theorem 10.3: for every `n`, if the lines of size at least 3 cover at most 13
  vertices, then the space is `n`-edge-colorable;
- this raises Hindman's corresponding big-line support threshold from 10 to 13.

The proof of Theorem 10.3 is exactly the split-coloring mechanism above.  The
computational part checks reduced linear-space isomorphism classes through 13
points.  The reported reduced-class count at `w=13` is **8,735,225,380**.  This
is a universal theorem computation, not something that can be transported
directly into a small Lean kernel certificate.

Important reproducibility caveats from the preprint itself:

- the full `n=13` Method-B LRAT proofs are about 31.5 TB, were checked during
  the computation, and were not stored;
- the complete explicit colorings for the enormous `n=14` computation were not
  retained;
- source and summaries are available/regenerable, but there is no small
  end-to-end certificate.

Therefore the preprint is mathematically important as evidence and as a proof
strategy, but citing it does not by itself close the exact Lean/kernel artifact
requirements for this bounty.  The useful direction for us is to restrict the
split-coloring computation to the much smaller high-cost terminal population
already isolated by the R2.H2 reductions.

## 3. Restricted scan of the 28,679 terminal rows

I implemented the full split-coloring test directly on the 28,679 canonical
chromatic-6 terminal rows (`chrom6_biglines_d6..d11`).  For each row:

1. take `W` as the union of its large blocks;
2. complete the big blocks by all uncovered pairs inside `W`;
3. choose an ordering of `W`;
4. solve the resulting list-coloring problem, where a line `A` may use color `c`
   only when `c < min A` or `c >= max A`;
5. validate properness on all intersecting lines.

A simple backtracking/list DSATUR implementation sufficed; no CP-SAT was
needed.  Initial experiments showed that natural canonical labels usually work.
More strikingly, only four cyclic shifts of the canonical vertex order are
needed:

```text
shift 0: 25,453 rows
shift 1:  2,045 rows
shift 2:  1,177 rows
shift 4:      4 rows
total:   28,679 rows
```

Here shift `s` orders vertex labels as `s,s+1,...,12,0,1,...,s-1` modulo 13,
restricted to the support `W` (which sometimes has only 12 points).

The resulting full-completion witnesses were independently verified:

```text
full independent verify rows 28679 bad 0
```

The verifier checks, for every big line and every completion pair, that:

- its color lies in the split list for the chosen ordering;
- intersecting lines receive different colors.

No row required shift 3 or a non-cyclic order in this scan.  This cyclic-shift
phenomenon is probably related to the standard round-robin one-factorization:
for the complete pair space, the cyclic sum coloring is itself a split coloring
after the natural linear order is chosen.  More precisely, for positions
`1<=a<b<=w`, the color

```text
c = (a+b-1) mod w          (using residues 0,...,w-1)
```

satisfies either `c>=b` when there is no wrap, or `c<a` after the wrap.  Thus
the classical round-robin edge coloring is a canonical split coloring of the
pair completion.  This gives a concrete algebraic explanation for why cyclic
vertex orders are effective, though it does not by itself prove the big-block
coloring theorem.

## 4. Certificate-size implications

There are two different witness notions.

### Full completion witnesses

A full witness colors both big lines and all completion pairs.  This is what
Hindman's extension lemma needs as the base reduced-space coloring.  A compact
prototype bitstream using

- 2 bits/row for the cyclic shift `0,1,2,4`, and
- each color encoded as its rank in its split-domain list, using
  `ceil(log2(domain_size))` bits,

has size:

```text
raw bitstream:       597,949 bytes
zstd -19 size:       518,082 bytes

A better sequential-rank encoding is much smaller.  Encode big lines first,
then completion pairs in descending maximum-position order.  For each line,
store the rank of its color among colors still available after excluding colors
of intersecting previously encoded lines.  This makes 659,122 of the about 1.49
million line color entries forced (zero bits).  The resulting independently
decoded stream is:

```text
raw bitstream:       190,987 bytes
zstd -19 size:       155,197 bytes
decode/compare:      28,679/28,679 exact, 0 bad
final stream bits:   1,527,894 of 1,527,896 (2 padding bits)
```
```

Thus a naive explicit full-completion witness layer is already at/above the
512 KiB scale before enumeration completeness evidence.  The sequential-rank
version is much better (about 155 KiB compressed) and is a viable alternative
to the round-robin terminal stream, but it is still a per-row witness layer
rather than a structural completeness proof.

### Big-line colors alone are not sufficient

One can strip pair-line colors and keep only the colors of the large blocks;
that stream is much smaller (about 120-170 KiB depending on encoding).  But it
is **not** a valid terminal coloring certificate by itself.  The uncovered pairs
of the original hypergraph still have to be colored.  The entire point of the
round-robin certificates was to supply those uncovered-pair colors
algebraically, and the point of Hindman completion is to supply them through
the split-colored reduced space.  A proper coloring of big blocks alone leaves
the residual pair edge-coloring problem unresolved.

Consequently the split approach is not automatically smaller than the existing
round-robin witness stream.  Its value depends on one of the following being
achieved:

1. a procedural/verified completion algorithm that reconstructs pair colors
   from a much smaller big-line witness;
2. a proof that pair colors have a canonical/algebraic form with only small
   corrections;
3. a structure theorem that split colorings always exist for the restricted
   cost/support population, avoiding per-row witnesses;
4. a compact certificate for only the reduced subspace relevant to each row.

## 5. Lean-ready theorem skeleton

The finite combinatorial part can be stated independently of the enumeration.
A possible Lean organization is:

```lean
structure SmallIntersectionFamily (n : Nat) where
  lines : Finset (Finset (Fin n))
  card_ge_two : ∀ A ∈ lines, 2 ≤ A.card
  pairwise_intersection_small :
    ∀ A ∈ lines, ∀ B ∈ lines, A ≠ B → (A ∩ B).card ≤ 1

def IsProperColoring {n} (S : SmallIntersectionFamily n)
    (f : {A // A ∈ S.lines} → Fin n) : Prop :=
  ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B

def IsSplitColoring {n} (S : SmallIntersectionFamily n)
    (f : {A // A ∈ S.lines} → Fin n) : Prop :=
  IsProperColoring S f ∧
  ∀ A, minPos A.1 > f A ∨ maxPos A.1 ≤ f A

def addPairPoint {n} (S : SmallIntersectionFamily n) :
    SmallIntersectionFamily (n+1) := ...

theorem hindman_split_extension {n} (S : SmallIntersectionFamily n)
    (f : {A // A ∈ S.lines} → Fin n) :
    IsSplitColoring S f →
    ∃ g, IsSplitColoring (addPairPoint S) g := ...
```

The proof of `hindman_split_extension` should follow the three-part color-class
decomposition above.  It uses only order/minmax arithmetic and disjointness, so
it is much easier than the hypergraph enumeration machinery.

The application theorem can then be separated cleanly:

```lean
theorem colorable_of_reduced_split_base
    (H : LinearHypergraph n)
    (W : Finset (Fin n))
    (hW : W = bigVertexSupport H)
    (h : exists split coloring of completionOn W) :
    EdgeColorable H n
```

The computational residue is only the existential `h` for the finitely many
reduced configurations that actually arise.

## 6. Assessment for R2.H2

Positive conclusions:

- Hindman's extension argument is rigorous, short, and Lean-friendly.
- The restricted terminal scan is a perfect 28,679/28,679 with fully
  independent validation.
- The cyclic-shift ordering result is much stronger than random relabeling and
  may have a real algebraic explanation connected to round-robin colorings.
- This route covers clique and low-clique terminal rows uniformly; there is no
  need for special direct fallback colorings.

Limitations/uncertainties:

- The universal Varadarajan threshold-13 theorem relies on a computation over
  billions of reduced linear-space classes and cannot currently serve as a
  small kernel certificate.
- Explicit full split witnesses are too large in naive compressed form.
- Big-line-only witnesses are insufficient unless pair completion is supplied.
- The scan is still per-terminal-row computation; it does not replace the
  enumeration-completeness proof object.

Best next mathematical question: determine whether, for these cost/support
restricted big-line families, the pair-completion coloring can always be chosen
in a small parameterized deformation of the canonical cyclic split edge
coloring.  If yes, split colorings may yield the structural proof that the
round-robin/SDR route failed to give because of Hall defects.
