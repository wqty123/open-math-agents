# Universal-star reusable Lean interface

Purpose: compact handoff for using the already compiled universal-star artifacts inside the
finite/dense Erdos19 chain.  This is not a new proof route and does not duplicate the PBD6
kernel census.

## Compiled artifacts

### `UniversalStarGeometry.lean`

Namespace `E19UniversalStarGeometry`; axioms checked as `[propext, Classical.choice, Quot.sound]`.

Reusable definitions:

```lean
starEdges E x       -- triples containing center x
petalUnion E x      -- union of the two endpoints of star petals
uncoveredPetals E x -- non-center vertices outside all petals
noncenterEdges E x  -- triples not containing x
samePetal E x u v   -- u,v lie in one star petal
```

Reusable theorems:

```lean
erase_petals_disjoint_of_linear
pairwise_petals_disjoint
card_petalUnion
petalUnion_subset_univ_erase
petalUnion_eq_univ_erase_of_sharp
card_uncoveredPetals
not_two_mem_same_petal_of_linear
no_noncenter_edge_of_same_petal
cross_petal_pair_unique
```

Mathematical content:

- In a linear 3-uniform family, distinct star petals are disjoint.
- `(petalUnion E x).card = 2 * (starEdges E x).card`.
- If center degree is `z` on `2z+1` vertices, petals cover every non-center vertex.
- In general, uncovered non-center vertices number exactly `(n−1)−2z`.
- No non-center triple uses two endpoints of one petal.
- Under ambient unique pair coverage, every pair from distinct petals is uniquely covered by a
  non-center triple.

### `UniversalStarSignedCompatibility.lean`

Namespace `E19UniversalStarSigned`; axioms checked as official three.

Core theorem:

```lean
linear_iff_no_two_agreements
```

For transversals on `Fin z × Bool`, intersection cardinality at most one is equivalent to the
absence of same-sign agreements in two distinct petal coordinates.  This is the signed-conflict
form useful after petal vertices are encoded as `(petal index, endpoint sign)`.

### `Core13SignedCompatibility.lean`

Fixed six-petal/core13 version of the same compatibility iff, useful for finite terminal tests.

## Exact universal-star/GDD interface

In the sharp case `n=2z+1`:

1. the center star uses `z` triples and `z` distinct petals;
2. non-center triples choose at most one endpoint per petal;
3. if the ambient system is Steiner/pair-complete, the non-center subsystem is a 3-GDD of type
   `2^z`;
4. color classes of that subsystem are partial parallel classes.

The GDD pair-coverage half is now formalized by `cross_petal_pair_unique`; the same-petal exclusion
is `no_noncenter_edge_of_same_petal`.

## Near-universal slack use

For non-sharp maximum degree, use:

```lean
card_uncoveredPetals : (uncoveredPetals E x).card = n - 1 - 2*z
```

This quantifies how many vertices lie outside the petal model.  It is the clean interface for
correction/resource arguments; it does not by itself solve coloring.

## Connection to the finite dense chain

The finite chain is now:

```text
CliqueExtraction.lean
  C.card = 6 clique
  → enumSix : Fin 6 → Finset (Fin 13)
  → enumSix_pairwise_nonempty / enumSix_linear

IncidencePBD.lean
  → incTypes A exact-cover semantics
  → block_card_eq_incidentTypes_add_private
    (block size = incident design-type count + singleton/private count)

PBD6IncidenceBridge.lean (kernel bundle)
  → incidence_types_census
  → S6 relabeling into one of ten exact canonical PBD nodes

PBD6ExactTypeAlignment.lean
  → exact node indices [15,19,68,85,249,323,361,383,557,591]
    align in order with padding `designOf 0..9`

IncidenceDegreeTransport.lean / IncidencePaddingCardBridge.lean
  → incident-type counts transport exactly through the census relabeling
  → block_card_eq_canonical_incident_add_private:
    |A i| = canonical incident degree at e i + private singleton count at i

PaddingClassification.lean
  → reflected semantic orbit classification of viable private padding
```

Direction conventions:

- census permutation direction is input/incidence labels → canonical representative labels;
- use `e.symm` for canonical→input transport;
- private-count vectors use the pullback action; do not implicitly reuse the point permutation
  in the forward direction.

## Caveats

- Universal-star/GDD structure is an interface, not an exact edge-coloring theorem.
- Full STS exact chromatic index `≤v` is still not a universal known theorem.
- These artifacts do not replace the remaining high-clique proofcert/transport work.
