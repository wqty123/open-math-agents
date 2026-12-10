# Forward generator layer-closure proof shape (2026-12-11)

This note sharpens the remaining completeness obligation after the consolidated invariant theorem.

## Induction statement

For each depth `k`, prove:

> For every family `P` of `k` large blocks that occurs as a proper prefix of some target-depth vertex-critical core satisfying the exact-H4/cost/lowclique hypotheses, the depth-`k` layer contains a representative `Q` vertex-isomorphic to `P`.

The final depth case is the same statement with `P` equal to the whole critical core.

## Induction step

Assume `P` is such a prefix and `Q` in the layer is isomorphic to `P` through a vertex permutation `σ`. Let `x` be the next block of the target core in any chosen enumeration order. Consider the candidate addition `σ(x)` to `Q` (or `σ^{-1}(x)`, depending on the orientation chosen in the implementation).

The extension loop enumerates **every** vertex subset of the relevant size, so `σ(x)` is tested. It survives every local prune because all prunes are invariant under vertex relabeling:

- pair disjointness/linearity: intersections and their cardinalities are preserved by a permutation;
- cost: block sizes are preserved;
- cost slack: depends only on total cost and target depth;
- degree potential: intersection degrees of corresponding blocks are preserved;
- replication: the number of blocks through a vertex is preserved after applying the permutation;
- `K6`-freeness: intersection cliques are preserved;
- prefix colorability: the block-intersection graph is unchanged up to isomorphism.

Therefore the layer either stores `Q+σ(x)` itself or merges it with another representative. Exact isomorphism-based merging is safe in either case: the stored representative is still isomorphic to `P+x`. This proves the induction step.

## Why no ordering lemma is needed

`forwardPrefixInvariant_of_proper_subset_critical` now proves that **every** proper subfamily of a vertex-critical core satisfies colorability, degree-potential, replication, cost, linearity, and composition constraints simultaneously. Hence any ordering of the final core can be used in the induction. There is no hidden dependency on choosing a favorable deletion ordering.

## What remains implementation-specific

The mathematical content above reduces generator completeness to two mechanized facts:

1. exact-incidence-isomorphism merge soundness: merged representatives really are vertex/block-incidence isomorphic;
2. implementation completeness of the extension loop: every legal vertex subset of the target sizes is tested.

Once those are kernelized or otherwise certified, the abstract layer-closure induction above is routine invariant transport. The expensive part is not combinatorial search logic but proving the relabeling invariance lemmas in Lean.

## Caveat noticed in the exactiso prototype

The prototype does not reject non-five-colorable intermediate states. That is not a completeness bug: such states are only extra work, because any true prefix of a critical core is five-colorable. It does mean the published layer sizes are upper bounds rather than the smallest possible search using all proven invariants.

## Lean relabeling transport now formalized

`GeneratorRelabelingInvariants.lean` independently compiles rc0/clean. It now proves:

- vertex relabeling induces a block-intersection graph isomorphism;
- five-colorability transport through that isomorphism;
- linearity, generator cost, replication, state cardinality, and block-intersection degree are invariant;
- most importantly, `forwardPrefixInvariant_relabelBlocks` transports the entire consolidated `ForwardPrefixInvariant` package through a vertex permutation, assuming only forward invariance of the target composition predicate.

This removes the main semantic transport burden from layer-closure induction. What remains is implementation-specific: exact incidence-isomorphism merge soundness and proof that the extension loop tests every candidate block.

## Clique-free transport update

`GeneratorRelabelingInvariants.lean` now also proves generic clique-freeness pullback along graph embeddings, subset inheritance for block-intersection graphs, and `cliqueFree6_relabelBlocks`. Thus the explicit `K6`-free pruning used by the prototype is also vertex-relabeling invariant, in addition to the consolidated prefix invariant package.

## Exact-isomorphism implementation audit

The exactiso implementation is conceptually sound as a canonical merge oracle:

1. Its invariant hash is not itself treated as equality.  It is only a bucket key; every pair in a
   bucket is checked by explicit backtracking incidence isomorphism.  Hash collisions therefore
   cannot create false positive merges.
2. The invariant is isomorphism-invariant: it uses only vertex degrees, incident block sizes,
   degrees of incident blocks, block degrees, and multiset counts of these data.  Hence genuinely
   isomorphic states cannot be separated into different buckets, so there are no false negatives
   from bucketing.
3. The backtracker colors point-vertices and block-vertices differently and checks every adjacency
   or non-adjacency to previously assigned vertices.  Since vertices are assigned in a fixed order,
   by the final assignment every unordered pair has been checked.  Thus acceptance is exact graph
   isomorphism of the colored incidence graphs, not merely invariant equality.
4. Block order inside a stored state is irrelevant because block-vertices may be permuted freely by
   the incidence-graph isomorphism.  This matches the intended finset semantics.
5. The extension loop enumerates every vertex subset of sizes 3, 4, and 5 independently of the
   order in which existing blocks were generated.  Therefore there is no hidden completeness
   dependence on generation order.

Consequently the remaining implementation-completeness burden is not the isomorphism test or the
extension loop.  It is the certified/kernelized proof that the pruning rules are applied exactly as
specified and that every canonical layer row witnessed in the output is produced by this process.
The semantic soundness of the principal pruning rules is now separately formalized in
`CriticalGeneratorInvariants.lean` and `GeneratorRelabelingInvariants.lean`.

## Cost-slack pruning soundness formalized

`cost_slack_prune_sound` is now in `CriticalGeneratorInvariants.lean`: if every remaining large
block costs at least two, the prefix cost plus twice the number of remaining slots exceeds the cap,
and a target-depth completion within the cap exists, contradiction.  The theorem compiles rc0 with
axioms `propext`, `Classical.choice`, and `Quot.sound`.  Together with the earlier degree-potential,
critical-prefix colorability, replication, linearity, composition, and relabeling transport results,
this closes the semantic soundness of the forward generator's principal pruning rules.
