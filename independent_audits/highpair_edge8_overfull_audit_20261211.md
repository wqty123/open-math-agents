# High-pair r2 edge-eight overfull audit (2026-12-11)

## Verdict

The disjoint-palette pure edge-eight route is not merely incomplete: its universal endpoint is false for the
current r2 exact-five scan semantics.

R1's scan of all35,214 r2-only exact-five solved rows found177 rows with a negative overfull slack.  All are
11-vertex subsets.  For example row248 has48 residual pair edges overall and an 11-vertex subset containing41
pair edges.  Eight colors can place at most floor(11/2)=5 edges of each color inside that subset, hence at most
40 edges total.  Therefore no proper eight-edge-coloring exists by the pigeonhole principle.

Consequently, if these rows satisfy the assumptions of `HighPairR2PairEdge8Endpoint`, that proposition is false.
It cannot be patched as a universal endpoint.  At least177 rows require mixed use of the low five colors on pair
edges while avoiding incident large-block colors.  The unified exactFive mixed certificate/static regeneration
route is therefore the correct mainline.

This does not contradict the earlier sample CP-SAT report unless a negative row was among the successful sample.
Any claimed eight-coloring of row248 or row44 would indicate solver/encoding/validation error.

## Small-order critical-graph observation

The literature classification of chromatic-index-critical graphs is still useful context: non-overfull critical
graphs of order13 are reported to all have maximum degree3, and there are no critical graphs of order12 or14.
Thus for 13-vertex maximum-degree-eight graphs, non-overfull class-II obstruction would have to be a smaller
overfull critical subgraph.  But the negative scan shows exactly that such overfull subgraphs do occur in the r2
family, so this cannot rescue a universal pure edge-eight theorem.

## Explicit certificate engineering measurement

Although pure edge-eight is not universal, the rowwise certificate experiment gives useful kernel-cost data for
the small r2 subclass.  A 3-bit-per-edge packed coloring in deterministic uncovered-pair order is about144 bits
(18 bytes) for a48-edge graph.  A bitwise fast properness checker validating color-class union segments reduced
kernel reduction cost substantially:

- one row plus `#eval`/single `rfl`: about0.91s total;
- ten repeated rows: 3.51s with the original pairwise checker;
- one hundred repeated rows with bitwise fast checker: **4.96s** (about50ms/row after batching/amortization);
- memory about0.84–1.08GB in this scratch setup.

This suggests that35,214 rows are not infeasible as chunked explicit certificates if needed.  The full35k row set
is only about634KB of color payload at18 bytes/row before row identities/permutations.  However explicit mixed
exactFive certificates or static regeneration may be a better unified format.

## Architectural recommendation

Do not pursue `HighPairR2PairEdge8Endpoint` as stated.  Replace it with either:

1. a unified mixed exactFive row certificate/static regeneration lane; or
2. a disjunctive rowwise lane where most rows use pair-eight certificates and the177 overfull rows use mixed
   certificates.

Option1 is conceptually cleaner and aligns with the already strong static inverse-slack results.
