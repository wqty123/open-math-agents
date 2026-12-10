# Round-robin/SDR structural proof skeleton for six-clique terminals

Status: research skeleton, not a finished proof. Computational observations are marked as such and must not be used as proof steps.

## 1. Exact algebraic certificate criterion

Let `H` be a linear hypergraph on a 13-vertex support `V`. Let `p : V -> Z/13` be a bijection. Color every uncovered pair `uv` by the cyclic round-robin color

`col_p(uv) = p(u) + p(v)  (mod 13)`.

Using the sum rather than the half-sum only multiplies every color by the unit `2`, so this convention is harmless.

For a vertex `v`, define

`T_H(v) = { w != v : w shares at least one large block with v }`,

`D_p(v) = {p(v)} union p(T_H(v)) subset Z/13`.

At `v`, the full round-robin coloring of `K13` uses every color except `2p(v)` on incident pairs. Deleting exactly the covered incident pairs leaves uncovered incident colors

`Z/13 \ (p(v) + D_p(v))`.

Therefore the colors absent at every vertex of a block `B` are exactly

`L_p(B) = intersection_{v in B} (p(v) + D_p(v))`.

**Exact certificate lemma.** If the family `{L_p(B) : B large block}` has a system of distinct representatives, then assigning those representatives to the large blocks and coloring all uncovered pairs by `col_p` is a proper 13-coloring of the pair completion of `H`.

This is the correct Lean interface. It avoids MAF/core peeling and leaves no residual forest.

## 2. Desired structural theorem

Target statement, possibly after adding finitely many explicit exceptional configurations:

```
theorem six_clique_round_robin_sdr
    (H : linear hypergraph on 13 vertices)
    (hsize : every large block has size 3..5)
    (hcost : cost(H) <= 23)
    (hsupport : support(H) in {12,13})
    (hcore : exists six pairwise intersecting large blocks) :
    exists p : V ~= Z/13,
      HasSDR (fun B => L_p H B)
```

A weaker but still useful version allows `p` from a small parameterized family of cyclic templates rather than all permutations.

## 3. Zero-safe blocks and Hall defects are both necessary

For a fixed `(H,p)`, call a block **zero-safe** if `L_p(B)=empty`.

An early small-sample observation suggested that every failure might be caused by a zero-safe block. That observation was false at scale. In a full scan of 29,596 anchored rows against the first1000 library templates (29,596,000 trials), R1 found:

- 1,889,898 successes;
- 15,478,539 failures with a zero-safe block;
- **12,227,563 failures with no zero-safe block but a Hall defect**.

A concrete counterexample is row448 with template3, where all per-block safe-color lists are nonempty but blocks `(2,4,7,9)` have union `{3,5,10}`, a Hall deficiency `3<4`.

Therefore there is **no universal Hall amplification lemma** of the form “no zero-safe block implies SDR”. The structural proof must control both phenomena:

1. zero-safe blocks;
2. small Hall defects, especially several blocks sharing a tiny common color pool.

A revised lemma may still hold after restricting core type, support/cost regime, or template family, but it cannot be assumed without proof.

## 4. Algebraic meaning of zero-safety

For a color `c` and vertex `v`, `c in p(v)+D_p(v)` means that either

1. `c=2p(v)` (the color naturally missing at `v` in the round-robin `K13` coloring), or
2. the vertex matched to `v` in color class `c` shares a block with `v`, so that pair edge is already covered.

Thus color `c` is safe for a block `B` exactly when, at every `v in B`, the color-`c` matching either leaves `v` unmatched or matches it into a block-neighbor. Since all vertices of `B` mutually share `B`, internal color-`c` matching edges inside `B` are always helpful.

This gives a combinatorial formulation independent of coordinates: choose a cyclic 1-factorization of `K13` labeled by `V`; every block must have a color whose matching is absorbed by the block-incidence relation.

## 5. Uniform-permutation counting obstruction

Let `Z_H(p)` be the number of zero-safe blocks. If one could prove `E[Z_H] < 1` for uniform random `p`, then `P(Z_H=0)>0` immediately, giving existence.

Computational observation, not proof: average `E[Z]` over random anchored rows is about `0.71`, but some rows have estimated `E[Z]` up to about `1.6`. Individual blocks can have empirical zero probability above `0.5`. Therefore the plain union bound and a uniform first-moment argument are insufficient.

Possible salvages:

1. use a nonuniform permutation distribution adapted to the core;
2. prove negative-correlation/inclusion-exclusion bounds strong enough to control `P(Z=0)` even when `E[Z]>1`;
3. split rows where uniform counting fails into a small explicit exceptional family;
4. use a deterministic algebraic placement for each PBD core type.

All four are open.

## 6. Why the six-clique core should help

For two intersecting blocks `B,C` meeting at `x`, the vertex `x` is a block-neighbor of every vertex in `B union C`. Hence intersections enlarge every `T_H(v)`, and therefore enlarge the candidate absent-color sets `p(v)+D_p(v)`. A six-clique creates many such constraints.

The dual PBD classification already reduces the six-core intersection skeleton to a tiny finite set:

- cost12/union7 Fano-minus-line core0;
- cost12/union13 pure star core13;
- cost15/union8 one-private Fano core9;
- a finite list of shallower cost18–22 cores.

The deep extension problem is concentrated in the first three low-cost types. Higher-cost cores admit at most one or two additional triples and should be finite/algebraically manageable.

## 7. Star-core normal form

For pure star core13 write the six core triples as `{z,a_i,b_i}` with disjoint outer pairs.

No extension block can contain `z`: if it also contains an outer vertex in petal `i`, it meets the `i`-th core triple in two vertices, violating linearity. Hence every extension block is a transversal choosing at most one vertex from each outer pair. Initially the uncovered pair graph is exactly

`K_{2,2,2,2,2,2}`

on the outer vertices, with `z` isolated.

A promising explicit placement is to put the outer pairs at nonzero residues

`(1,2),(3,4),(5,6),(7,8),(9,10),(11,12)`

whose pair sums `3,7,11,2,6,10` are distinct modulo13. The covered intra-petal edge color is absent at both endpoints, so the six core blocks receive six distinct colors. The center `z` is fully saturated and imposes no constraint.

Open problem: prove that the internal covered edges of each transversal create a further distinct spare color for that transversal. Fixed-template computation shows that one fixed pairing does not cover every transversal, so the proof must use the actual extension configuration or allow a parameterized family of pair placements.

## 8. Fano-core route

For Fano-minus-line core0 and its one-private extension core9, the intersection skeleton is the six lines of a Fano plane with one line removed. Its automorphism group has order24. Cost slack is 11 or8, so at most five/four additional triples, respectively, with penalties for quadruples.

Possible proof skeleton:

1. normalize the six core triples onto the explicit Fano-minus-line incidence pattern;
2. assign positions modulo13 to the seven core vertices using a finite algebraic table;
3. verify once that the six core triples receive distinct safe colors;
4. prove an extension lemma using the fact that every remaining vertex/block has bounded cost and must either intersect many core lines or live in one of a few disjointness types.

Step 4 is the real gap. Disjoint extension blocks do occur computationally, so a pure density argument is insufficient.

## 9. Proposed Lean decomposition

### Exact, probably formalizable now

```
def roundRobinColor (p : Fin 13 -> Fin 13) (u v : Fin 13) : Fin 13 :=
  p u + p v

def blockNeighborPositions (H) (p) (v) : Finset (Fin 13) :=
  insert (p v) ((blockNeighbors H v).image p)

def safeColors (H) (p) (B) : Finset (Fin 13) :=
  B.vertices.inf fun v => (blockNeighborPositions H p v).image (fun x => p v + x)
```

Then prove:

```
theorem proper_of_roundRobin_sdr
    (p : Fin 13 -> Fin 13) (hp : Bijective p)
    (bc : LargeBlocks H -> Fin 13)
    (hinj : Injective bc)
    (hsafe : forall B, bc B in safeColors H p B) :
    ProperColoring (pairCompletion H) 13
```

This is certificate verification, not existence.

### Structural theorem to isolate

```
theorem exists_roundRobin_sdr_of_sixClique
    ... hypotheses ... :
    exists p bc, Bijective p /\ Injective bc /\
      forall B, bc B in safeColors H p B
```

### Intermediate lemmas worth independent proof certificates

1. PBD exact-cover classification for six/seven pairwise-intersecting blocks.
2. Star/Fano normalization lemmas.
3. Restricted Hall-defect classification or amplification lemma (the universal version is false).
4. Zero-free permutation lemma for each low-cost core type.
5. Finite dense-core shallow extension lemma.

## 10. Recommended immediate mathematical attack

Do not start with all configurations. First prove the theorem for the dominant triple-only support13/m11 case. There every vertex has replication exactly3, `|T_H(v)|=6`, and every `D_p(v)` has size7. This is the cleanest case:

- six pairwise-intersecting triples are either a star or Fano-minus-line;
- star extensions are exact transversals of six pairs;
- Fano extensions live on a small union/cost budget.

If even this case resists a uniform proof, identify the minimal exceptional subclass computationally and design one parameterized template family for it. Success there would cover the structurally hardest high-depth rows; lower-depth quadruple cases have more slack and should be easier, not harder.
