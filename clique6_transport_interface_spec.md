# Transport interface for the fifteen-core classification

This note specifies the missing layer between the finite fifteen-core classification theorem and
compact-v10 core endpoints.  The goal is to make canonicalization an untrusted search artifact:
all completeness is proved by explicit case analysis and bounded positive inversion inside Lean.

## 1. Input objects

Let `A0,...,A5` be six distinct pairwise-intersecting large blocks in the ambient reduced leaf.
Assume:

```text
3≤|Ai|≤5
total cost≤23
ambient large-block support≥12
linearity of the ambient family
```

The order of the `Ai` is arbitrary and part of the input.  No canonical ordering is trusted.

For every vertex `x` in the union of the six blocks define

```text
Q(x) = { i : x ∈ Ai }.
```

Every `Q(x)` is nonempty.  Vertices with `|Q(x)|≥2` are design/intersection vertices; vertices
with `|Q(x)|=1` are private vertices.

## 2. PBD type relabeling witness

Linearity and pairwise intersection imply that the design vertices form an exact decomposition of
the edges of `K6`.  The handwritten census should not merely conclude a type number.  It should
produce a structure of the form

```text
Σ d : PBD6Type, Σ π : Fin 6 ≃ Fin 6,
  DesignRelabeledBy π (designOf A) = canonicalDesign d
```

where `canonicalDesign d` is one of the ten explicit representatives `D0,...,D9`.

Important detail: the witness is a **core-index permutation**, not yet a vertex permutation of
`Fin 13`.  It relabels which ambient block is called index `i`.

The minimum-cost arithmetic then eliminates `D0,D1,D2,D3,D6`.  Therefore the padded search only
needs `D4,D5,D7,D8,D9`.

## 3. Bounded private-vector positive inversion

For a fixed design type `d`, let `incidentCount d i` be the number of canonical design blocks
containing index `i`.  After relabeling by `π`, every ambient block satisfies

```text
|A_{π^{-1} i}| = incidentCount d i + privateCount i
```

where `privateCount i` lies in the explicit finite interval

```text
max(0,3-incidentCount d i) ≤ privateCount i ≤ 5-incidentCount d i.
```

Lean can enumerate these intervals directly.  The checker should scan all candidate private
vectors, apply size/cost/support arithmetic, and compare the input pair `(design,privateCount)`
with each of the eighteen representative pairs under all720 permutations of core indices.

The desired theorem is positive inversion, not correctness of an external canonicalizer:

```text
if the input design/private data satisfies the bounds and arithmetic constraints,
then the bounded scan returns some rep j and permutation ρ
```

with explicit evidence

```text
relabel ρ inputDesign = repDesign j
relabel ρ inputPrivateVector = repPrivateVector j.
```

Because the scan itself is defined inside Lean and the input vector lies in the same finite
interval enumeration, completeness is a finite exhaustive proof obligation.  The external
canonicalization algorithm used to discover the eighteen representatives is not part of the trusted
logical pipeline.

## 4. From index/data equality to a vertex permutation

Suppose positive inversion gives representative `j` and core-index permutation `ρ`.  A concrete
vertex transport permutation is then constructed in three layers.

### 4.1 Intersection vertices

For each design block `q ⊆ Fin 6` of `repDesign j`, there is:

- a unique representative vertex `y` whose incident core-block set is `q`;
- a unique input vertex `x` whose relabeled incident set is `q`.

Existence follows because `q` covers the pairs of its indices; uniqueness follows from linearity,
since two distinct vertices cannot share two block indices.  Map `y ↦ x`.

This partial map is injective: distinct design blocks correspond to distinct input vertices,
again by linearity.

### 4.2 Private vertices

For each core index `i`, the representative and input have the same private count after `ρ`.
Choose any bijection between these two finite sets of private vertices and extend the partial map.

No geometric choice is needed: a private vertex belongs to exactly one of the six blocks, so any
bijection preserves all six block images.

### 4.3 Vertices outside the core support

The partial map is now a bijection between representative core support and input core support.
Extend it arbitrarily to a permutation

```text
σ : Fin 13 ≃ Fin 13
```

by matching the complement of the representative support with the complement of the input support.
This is legitimate because the compact-v10 endpoint only requires containment of the images in the
ambient large-block family; unused vertices may map anywhere.

This is the layer that can reuse the already-developed unused-support permutation transport
machinery.

## 5. Output shape consumed by compact-v10

For each of the fifteen viable representatives (solutions excluding `4,11,14`), define
`coreIndexOfRep j`.  The classification transport theorem should have the shape

```text
theorem fifteen_core_transport
    (six pairwise-intersecting large blocks and arithmetic hypotheses) :
  ∃ ci : Fin 15, ∃ σ : Fin 13 ≃ Fin 13,
    imageFamily σ (stateOf (CORE ci) (CAND ci) []) ⊆
      ambientLargeFamily
```

More precisely, the proof first obtains a representative index `j`, permutation witnesses `π/ρ`,
then constructs `σ` as above.  The three excluded solutions `4,11,14` are eliminated before this
stage by support viability.

Once this theorem exists, a highclique leaf can be split as:

```text
rcases fifteen_core_transport ... with ⟨ci,σ,hsub⟩
fin_cases ci
```

and each branch can invoke the corresponding compact-v10 endpoint after transporting its hypotheses
along `σ`.

## 6. Required positive representative data

`clique6_incidence_decomposition.json` contains the concrete positive data needed for the fifteen
representatives:

- concrete six block masks/vertex lists;
- every support vertex's incident core-block tuple;
- intersection versus private vertex partition;
- solution index, design type, cost/support;
- verification that joint `(design,private)` canonical keys match the expected core map.

This data validates the representatives themselves.  The bounded positive-inversion theorem is
still required for arbitrary input vectors.

## 7. Support viability interface

The exclusion theorem needs the reduced leaf's exact global arithmetic in the form:

```text
totalCost core + totalCost additionalLargeBlocks ≤23
support(union all large blocks) ≥12
```

Every additional large block has size at least3, hence cost at least2 and can contribute at most3
new support vertices.  Therefore a cost22/support10 core cannot be part of such a leaf: no cost
budget remains for even one additional large block, so support remains10.

Formalization should state this as a small inequality lemma over the actual global cost/support
definitions rather than as a heuristic filter.

## 8. What remains to implement

1. Encode the ten canonical PBD types and the handwritten census with explicit `π` witnesses.
2. Encode bounded private intervals and the positive-inversion scan over representatives/S6.
3. Prove the scan complete by finite interval exhaustion.
4. Construct support/permutation transport from intersection/private decomposition.
5. Align cost/support exclusion with the exact reduced-leaf definitions.
6. Connect the resulting `Σ ci σ` theorem to the fifteen compact-v10 endpoints.

No external canonicalization or nauty computation needs to be trusted.
